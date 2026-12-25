import IGBlueprint.Lib.NoCrossEvent

/-!
# There is no first event

`end_zero` and `end_deck`: the event of `first_event` cannot happen, neither on the lift on which the contact
is nor on another one. The lifts of the arguments along the two strands give a value of the gap at the event which its
sign excludes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.NoCross

variable {P β c : ℝ} {x y : ℝ → ℂ} {Sx Sy : ℝ → ℝ → ℝ} {s0 t0 s1 t1 : ℝ} {e0 e1 : Side} {D0 D1 : ℤ}

/-! ## Arguments, far times, the principal argument -/

/-- Arguments of equal or opposite vectors differ by a multiple of `π`. -/
private theorem argOf_sub {u v : ℝ} {z w : ℂ} (h : ArgOf u z) (h' : ArgOf v w) (hzw : w = z ∨ w = -z) :
    ∃ n : ℤ, u - v = n * π := by
  obtain ⟨hz, hzu⟩ := h
  obtain ⟨-, hwv⟩ := h'
  have hn : ‖w‖ = ‖z‖ := by rcases hzw with h | h <;> simp [h]
  have hz' : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have h3 : (‖z‖ : ℂ) ^ 2 * cis u ^ 2 = (‖z‖ : ℂ) ^ 2 * cis v ^ 2 := by
    rw [← mul_pow, ← mul_pow, ← hzu, ← hn, ← hwv]
    rcases hzw with h | h <;> simp [h]
  have h4 := mul_left_cancel₀ (pow_ne_zero 2 hz') h3
  unfold cis at h4
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int] at h4
  obtain ⟨n, hn'⟩ := h4
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn'
  simp at this
  linarith

private theorem argOf_add_int {u : ℝ} {z : ℂ} (h : ArgOf u z) (q : ℤ) : ArgOf (u + fullTurn * q) z := by
  refine ⟨h.1, ?_⟩
  have : cis (u + fullTurn * q) = cis u := by
    unfold cis fullTurn
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨q, by push_cast; ring⟩
  rw [this]
  exact h.2

private theorem liftOn_add {Q : Set (ℝ × ℝ)} {a b : ℝ → ℂ} {F : ℝ → ℝ → ℝ} (h : LiftOn Q a b F) (q : ℤ) :
    LiftOn Q a b (fun s t => F s t + fullTurn * q) :=
  ⟨h.1.add continuousOn_const, fun s t hs hne => argOf_add_int (h.2 s t hs hne) q⟩

private theorem far_real {g : ℝ → ℝ} (hg : Continuous g) (he : Tendsto g atTop atTop) (a M N : ℝ) :
    ∃ T, N < T ∧ a < T ∧ M < g T ∧ ∀ s ∈ Ico a T, g s < g T := by
  set N' := max N a + 1 with hN'
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := N')).bddAbove_image hg.continuousOn
  set M' := max B M + 1 with hM'
  set E := Ici a ∩ g ⁻¹' Ici M' with hE
  have hne : E.Nonempty := by
    obtain ⟨s, h1, h2⟩ := ((eventually_ge_atTop a).and (he.eventually_ge_atTop M')).exists
    exact ⟨s, h1, h2⟩
  have hbd : BddBelow E := ⟨a, fun s hs => hs.1⟩
  have hcl : IsClosed E := isClosed_Ici.inter (isClosed_Ici.preimage hg)
  have hT := hcl.csInf_mem hne hbd
  set T := sInf E with hTd
  have h3 : M' ≤ g T := hT.2
  have hTN : N' < T := by
    by_contra hc
    have := hB (mem_image_of_mem g (show T ∈ Icc a N' from ⟨hT.1, not_lt.mp hc⟩))
    have := le_max_left B M
    linarith
  have h1 : N < T := by have := le_max_left N a; linarith
  have h2 : a < T := by have := le_max_right N a; linarith
  have h4 : M < g T := by have := le_max_right B M; linarith
  refine ⟨T, h1, h2, h4, fun s hs => ?_⟩
  by_contra hc
  have : T ≤ s := csInf_le hbd ⟨hs.1, le_trans h3 (not_lt.mp hc)⟩
  linarith [hs.2]

private theorem far_of {z : ℝ → ℂ} (hz : Continuous z) (he : Tendsto (fun s => |(z s).re|) atTop atTop) (a M N : ℝ) :
    ∃ (T : ℝ) (d : Bool), N < T ∧ Far z a T d ∧ (d = true → M < (z T).re) ∧ (d = false → (z T).re < -M) := by
  have hg : Continuous fun s => (z s).re := Complex.continuous_re.comp hz
  obtain ⟨N0, h0⟩ := eventually_atTop.mp (he.eventually_ge_atTop 1)
  have hz0 : ∀ u ≥ N0, (z u).re ≠ 0 := by
    intro u hu hu0
    have := h0 u hu
    rw [hu0, abs_zero] at this
    linarith
  have hsign : ∀ s ≥ N0, 0 < (z s).re * (z N0).re := by
    intro s hs
    by_contra hc
    have : (0 : ℝ) ∈ uIcc (z s).re (z N0).re := by
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne (hz0 N0 le_rfl) with h | h
      · have : 0 ≤ (z s).re := by
          by_contra hh
          exact hc (mul_pos_of_neg_of_neg (not_le.mp hh) h)
        exact Or.inr ⟨h.le, this⟩
      · have : (z s).re ≤ 0 := by
          by_contra hh
          exact hc (mul_pos (not_le.mp hh) h)
        exact Or.inl ⟨this, h.le⟩
    obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc (f := fun s => (z s).re) (a := s) (b := N0) hg.continuousOn this
    rw [uIcc_of_ge hs] at hu
    exact hz0 u hu.1 hu0
  rcases lt_or_gt_of_ne (hz0 N0 le_rfl) with hp | hp
  · have hneg : ∀ s ≥ N0, (z s).re < 0 := fun s hs => by
      by_contra h
      exact absurd (hsign s hs) (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (not_lt.mp h) hp.le))
    have ht : Tendsto (fun s => -(z s).re) atTop atTop :=
      he.congr' (eventually_atTop.mpr ⟨N0, fun s hs => abs_of_neg (hneg s hs)⟩)
    obtain ⟨T, h1, h2, h3, h4⟩ := far_real hg.neg ht a M N
    have h3' : M < -(z T).re := h3
    refine ⟨T, false, h1, ⟨h2, fun s hs => ?_⟩, fun h => by simp at h, fun _ => by linarith⟩
    have : -(z s).re < -(z T).re := h4 s hs
    simp only [Bool.false_eq_true, ite_false]
    linarith
  · have ht : Tendsto (fun s => (z s).re) atTop atTop :=
      he.congr' (eventually_atTop.mpr ⟨N0, fun s hs =>
        abs_of_pos ((pos_iff_pos_of_mul_pos (hsign s hs)).mpr hp)⟩)
    obtain ⟨T, h1, h2, h3, h4⟩ := far_real hg ht a M N
    refine ⟨T, true, h1, ⟨h2, fun s hs => ?_⟩, fun _ => h3, fun h => by simp at h⟩
    simpa using h4 s hs

private theorem nrm_neg_pos {z : ℂ} (h : 0 < z.re) : nrm (-z) = nrm z + π := by
  have : ¬ 0 < (-z).re := by simp; exact h.le
  unfold nrm
  rw [ite_eq_right this, ite_eq_left h, neg_neg, add_comm]

private theorem nrm_neg_neg {z : ℂ} (h : z.re < 0) : nrm (-z) = nrm z - π := by
  have h1 : 0 < (-z).re := by simpa using h
  have h2 : ¬ 0 < z.re := not_lt.mpr h.le
  unfold nrm
  rw [ite_eq_left h1, ite_eq_right h2]
  ring

/-! ## Arrivals -/

private theorem deck_inj (k : ℤ) {z w : ℂ} : deck k z = deck k w ↔ z = w := by
  unfold deck
  exact add_left_inj _

private theorem deck_re (k : ℤ) (z : ℂ) : (deck k z).re = z.re := by simp [deck]

private theorem deck_ne {k : ℤ} (hk : k ≠ 0) (z : ℂ) : deck k z ≠ z := by
  intro h
  unfold deck at h
  have h1 : (fullTurn : ℂ) * (k : ℂ) * Complex.I = 0 := by linear_combination h
  have h2 : fullTurn ≠ 0 := by unfold fullTurn; positivity
  simp [h2, hk, Complex.I_ne_zero] at h1

private theorem expTurn_deck' (j : ℤ) (u v : ℂ) : expTurn (deck j u) (deck j v) = expTurn u v + j * fullTurn := by
  have h1 : deck j v - deck j u = v - u := by unfold deck; ring
  have h3 : (deck j u).im = u.im + j * fullTurn := by simp [deck, mul_comm]
  unfold expTurn
  rw [h1, h3]
  by_cases h : u = v
  · rw [ite_eq_left h, ite_eq_left ((deck_inj j).mpr h)]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun hh => h ((deck_inj j).mp hh))]
    ring

private theorem arr_up {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e : Side} {D : ℤ} (k : ℤ)
    (h : Arr a b Sa Sb s t e D) : Arr (up k a) (up k b) Sa Sb s t e D := by
  obtain ⟨f, hs, h1, h2, m, n, hD, h3, h4⟩ := h
  have hex : ∀ (a : ℝ → ℂ) u, Complex.exp (up k a u) = Complex.exp (a u) := fun a u => exp_deck k (a u)
  have hht : ∀ u, ht f e (up k b) u = ht f e b u := fun u => by unfold ht; rw [hex]
  have hLam : ∀ (a : ℝ → ℂ) u v, Lam f (up k a u) (up k a v) = Lam f (a u) (a v) + k * fullTurn := by
    intro a u v
    unfold Lam
    rw [hex, hex]
    have : expTurn (up k a u) (up k a v) = expTurn (a u) (a v) + k * fullTurn := expTurn_deck' k (a u) (a v)
    rw [this]
    ring
  refine ⟨f, ?_, ?_, ?_, m + k, n + k, by omega, ?_, ?_⟩
  · unfold Str at hs ⊢
    simp only [hex]
    exact hs
  · simpa only [hht] using h1
  · simpa only [hht] using h2
  · filter_upwards [h3] with u hu
    rw [hLam]
    push_cast
    linear_combination hu
  · filter_upwards [h4] with u hu
    rw [hLam, hex]
    push_cast
    linear_combination hu

private theorem arr_unique {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e e' : Side} {D D' : ℤ} (ha : Sec a Sa s)
    (hb : Sec b Sb t) (h : a s = b t) (hA : Arr a b Sa Sb s t e D) (hA' : Arr a b Sa Sb s t e' D') :
    e = e' ∧ D = D' := by
  obtain ⟨f, hf⟩ := hA
  have hf' := arr_chart ha hb h hA' hf.1
  obtain ⟨-, h1, -, m, n, hD, h3, h4⟩ := hf
  obtain ⟨-, -, h2', m', n', hD', h3', h4'⟩ := hf'
  have he : e = e' := by
    by_contra hne
    have : ∀ u, ht f e' b u = -ht f e b u := by
      intro u
      unfold ht
      cases e <;> cases e' <;> simp [Side.sign] at hne ⊢
    obtain ⟨u, hu1, hu2⟩ := (h2'.and_eventually h1).exists
    rw [this] at hu1
    linarith
  subst he
  refine ⟨rfl, ?_⟩
  obtain ⟨u, hu1, hu2⟩ := (h3.and h3').exists
  obtain ⟨v, hv1, hv2⟩ := (h4.and h4').exists
  have h2pi : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hm : (m : ℝ) = m' := mul_left_cancel₀ h2pi (by rw [← hu1, ← hu2])
  have hn : (n : ℝ) = n' := mul_left_cancel₀ h2pi (by linarith)
  have hm' : m = m' := by exact_mod_cast hm
  have hn' : n = n' := by exact_mod_cast hn
  omega

open Classical in
/-- The sign of the side from which `b` arrives. -/
private def sg (a b : ℝ → ℂ) (Sa Sb : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  if h : ∃ e D, Arr a b Sa Sb s t e D then (Classical.choose h).sign else 0

private theorem sg_eq {a b : ℝ → ℂ} {Sa Sb : ℝ → ℝ → ℝ} {s t : ℝ} {e : Side} {D : ℤ} (ha : Sec a Sa s)
    (hb : Sec b Sb t) (h : a s = b t) (hA : Arr a b Sa Sb s t e D) : sg a b Sa Sb s t = e.sign := by
  have hex : ∃ e D, Arr a b Sa Sb s t e D := ⟨e, D, hA⟩
  unfold sg
  rw [dite_eq_left hex]
  obtain ⟨D', hD'⟩ := Classical.choose_spec hex
  rw [(arr_unique ha hb h hD' hA).1]

/-! ## The values at a meeting -/

section Values

variable {c' : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {Tc σ σ' u0 v : ℝ} {p : ℂ} {I J : Set ℝ} {ℓ ℓ' : ℝ → ℝ}

private theorem val_add (κ : ℝ) (h : Val c' S Tc I ℓ σ p u0 v) : Val c' S Tc I (fun u => ℓ u + κ) σ p u0 (v + κ) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, w, k, hw, h2, h3, h4⟩
  · exact Or.inl ⟨h1, by simp [h2]⟩
  · refine Or.inr ⟨h1, w, k + κ, hw, fun u hu h5 h6 => ⟨(h2 u hu h5 h6).1, ?_⟩,
      fun u hu h5 h6 => ⟨(h3 u hu h5 h6).1, ?_⟩, by rw [h4]; ring⟩
    · simp only [(h2 u hu h5 h6).2]; ring
    · simp only [(h3 u hu h5 h6).2]; ring

private theorem val_congr (h : Val c' S Tc I ℓ σ p u0 v) {r : ℝ} (hr : 0 < r)
    (hJ : ∀ u ∈ J, |u - u0| < r → u ∈ I ∧ (c' u ≠ p → ℓ' u = ℓ u)) (h0 : c' u0 ≠ p → ℓ' u0 = ℓ u0) :
    Val c' S Tc J ℓ' σ p u0 v := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, w, k, hw, h2, h3, h4⟩
  · exact Or.inl ⟨h1, by rw [h2, h0 h1]⟩
  · have hm := min_le_left w r
    have hm' := min_le_right w r
    refine Or.inr ⟨h1, min w r, k, lt_min hw hr, fun u hu h5 h6 => ?_, fun u hu h5 h6 => ?_, h4⟩
    · obtain ⟨g1, g2⟩ := hJ u hu (by rw [abs_lt]; constructor <;> linarith)
      obtain ⟨g3, g4⟩ := h2 u g1 h5 (by linarith)
      exact ⟨g3, by rw [g2 g3, g4]⟩
    · obtain ⟨g1, g2⟩ := hJ u hu (by rw [abs_lt]; constructor <;> linarith)
      obtain ⟨g3, g4⟩ := h3 u g1 (by linarith) h6
      exact ⟨g3, by rw [g2 g3, g4]⟩

private theorem val_sig (h : Val c' S Tc I ℓ σ p u0 v) (hs : c' u0 = p → σ = σ') : Val c' S Tc I ℓ σ' p u0 v := by
  by_cases hc : c' u0 = p
  · rwa [← hs hc]
  · rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact absurd h1 hc

private theorem val_ne (h : Val c' S Tc I ℓ σ p u0 v) (hc : c' u0 ≠ p) : v = ℓ u0 := by
  rcases h with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact absurd h1 hc

private theorem val_up (k : ℤ) : Val (up k c') S Tc I ℓ σ (deck k p) u0 v ↔ Val c' S Tc I ℓ σ p u0 v := by
  unfold Val up
  simp only [ne_eq, deck_inj]

end Values

/-! ## Secant lifts of one line -/

private theorem sg_symm {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (hP : 0 < P) (hl : Line P β z S) {u v : ℝ} (hu : 0 < u)
    (hv : 0 < v) (hne : u ≠ v) (he : z u = z v) : sg z z S S u v = -sg z z S S v u := by
  obtain ⟨e, D, htc, -⟩ := self_touch hP hl (m := 0) (Or.inl rfl) hv hu (Or.inr hne.symm) (by simp [deck, he])
  rw [up_zero] at htc
  rw [sg_eq (hl.sec u hu) (hl.sec v hv) he htc.back, sg_eq (hl.sec v hv) (hl.sec u hu) he.symm htc.arr, opp_sign]

/-- The two values of a secant lift of `z` at a pair of times `v < u`: along the row and along the column. -/
private theorem self_val {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (hP : 0 < P) (hl : Line P β z S) {a T : ℝ} (ha : 0 < a)
    {A : ℝ → ℝ → ℝ} (hA : LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} z z A) {Tz : ℝ → ℝ}
    (hT : ∀ u v e D, u ∈ Icc a T → v ∈ Icc a T → u ≠ v → z u = z v → Arr z z S S u v e D → Tz v - Tz u = fullTurn * D)
    {u v : ℝ} (hv : a ≤ v) (huv : v < u) (hu : u ≤ T) :
    ∃ w, Val z S (Tz u) (Icc a T) (fun u' => A u' v) (sg z z S S u v) (z v) u w ∧
      Val z S (Tz v) (Icc a T) (fun v' => A u v') (-sg z z S S u v) (z u) v w := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ u - v = 3 * δ := ⟨(u - v) / 3, by linarith, by ring⟩
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have hsub : Icc (u - δ) (min (u + δ) T) ×ˢ Icc (max (v - δ) a) (v + δ)
      ⊆ {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} := by
    rintro ⟨u', v'⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨le_trans (le_max_right _ _) h3, ?_, h2.trans (min_le_right _ _)⟩
    simp only at h1 h4 ⊢
    linarith
  have hF : LiftOn (Icc (u - δ) (min (u + δ) T) ×ˢ Icc (max (v - δ) a) (v + δ)) z z A :=
    ⟨hA.1.mono fun p hp => ⟨hsub hp.1, hp.2⟩, fun s t hst hne => hA.2 s t (hsub hst) hne⟩
  have h1 : u - δ < min (u + δ) T := lt_min (by linarith) (by linarith)
  have h2 : max (v - δ) a < v + δ := max_lt (by linarith) (by linarith)
  have h3 : u ∈ Icc (u - δ) (min (u + δ) T) := ⟨by linarith, le_min (by linarith) hu⟩
  have h4 : v ∈ Icc (max (v - δ) a) (v + δ) := ⟨max_le (by linarith) hv, by linarith⟩
  have hm : z u = z v → ∃ (e : Side) (D : ℤ), sg z z S S u v = e.sign ∧ Tz v - Tz u = fullTurn * D ∧
      ((v = v + δ ∧ Meet z z S S u v e D) ∨ Touch z z S S u v e D) := by
    intro he
    obtain ⟨e, D, htc, -⟩ := self_touch hP hl (m := 0) (Or.inl rfl) hu0 hv0 (Or.inr huv.ne') (by simp [deck, he])
    rw [up_zero] at htc
    exact ⟨e, D, sg_eq (hl.sec u hu0) (hl.sec v hv0) he htc.arr,
      hT u v e D ⟨by linarith, hu⟩ ⟨hv, by linarith⟩ huv.ne' he htc.arr, Or.inr htc⟩
  obtain ⟨w, g1, g2⟩ := val_ex (Ta := Tz u) (Tb := Tz v) h1 h2 h3 h4 (hl.sec u hu0) (hl.sec v hv0) hF hm
  refine ⟨w, val_congr g1 hδ0 (fun u' hu' h => ?_) (fun _ => rfl), val_congr g2 hδ0 (fun v' hv' h => ?_) (fun _ => rfl)⟩
  · rw [abs_lt] at h
    exact ⟨⟨by linarith, le_min (by linarith) hu'.2⟩, fun _ => rfl⟩
  · rw [abs_lt] at h
    exact ⟨⟨max_le (by linarith) hv'.1, by linarith⟩, fun _ => rfl⟩

/-- The secant lift of `z` seen from the point at the time `u1`, with the jump `ε π` and the constant `κ`. -/
private def ref (A : ℝ → ℝ → ℝ) (u1 ε κ u : ℝ) : ℝ := (if u1 < u then A u u1 else A u1 u + ε * π) + κ

private theorem ref_hi {A : ℝ → ℝ → ℝ} {u1 ε κ u : ℝ} (h : u1 < u) : ref A u1 ε κ u = A u u1 + κ := by
  unfold ref
  rw [ite_eq_left h]

private theorem ref_lo {A : ℝ → ℝ → ℝ} {u1 ε κ u : ℝ} (h : ¬u1 < u) : ref A u1 ε κ u = A u1 u + ε * π + κ := by
  unfold ref
  rw [ite_eq_right h]

private theorem ref_row {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {a T Tc σ u v w : ℝ} {p : ℂ} {A : ℝ → ℝ → ℝ} (ε κ : ℝ)
    (huv : v < u) (h : Val z S Tc (Icc a T) (fun u' => A u' v) σ p u w) :
    Val z S Tc (Icc a T) (ref A v ε κ) σ p u (w + κ) := by
  refine val_congr (val_add κ h) (sub_pos.mpr huv) (fun u' hu' h' => ?_) (fun _ => ref_hi huv)
  rw [abs_lt] at h'
  exact ⟨hu', fun _ => ref_hi (by linarith)⟩

private theorem ref_col {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} {a T Tc σ u v w : ℝ} {p : ℂ} {A : ℝ → ℝ → ℝ} (ε κ : ℝ)
    (huv : v < u) (h : Val z S Tc (Icc a T) (fun v' => A u v') σ p v w) :
    Val z S Tc (Icc a T) (ref A u ε κ) σ p v (w + (ε * π + κ)) := by
  refine val_congr (val_add (ε * π + κ) h) (sub_pos.mpr huv) (fun v' hv' h' => ?_)
    (fun _ => by rw [ref_lo (not_lt.mpr huv.le), add_assoc])
  rw [abs_lt] at h'
  exact ⟨hv', fun _ => by rw [ref_lo (not_lt.mpr (by linarith : v' ≤ u)), add_assoc]⟩

private theorem ref_diag {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (hl : Line P β z S) {a T : ℝ} (ha : 0 < a) {A : ℝ → ℝ → ℝ}
    {κ0 w : ℝ} (hw : 0 < w) (hd : ∀ u v, a ≤ v → v < u → u ≤ T → u - v < w → A u v = S v u + κ0) {u1 : ℝ}
    (h1 : u1 ∈ Icc a T) (Tc ε κ : ℝ) :
    Val z S Tc (Icc a T) (ref A u1 ε κ) ε (z u1) u1 (Tc + (κ0 + κ) + ε * π / 2) := by
  have hu1 : 0 < u1 := ha.trans_le h1.1
  obtain ⟨w', hw', -, hinj, -, -⟩ := hl.sec u1 hu1
  have hm := min_le_left w w'
  have hm' := min_le_right w w'
  have hself : u1 ∈ Icc (u1 - w') (u1 + w') := ⟨by linarith, by linarith⟩
  refine Or.inr ⟨rfl, min w w', κ0 + κ, lt_min hw hw', fun u hu h2 h3 => ?_, fun u hu h2 h3 => ?_, rfl⟩
  · have hmem : u ∈ Icc (u1 - w') (u1 + w') := ⟨by linarith, by linarith⟩
    refine ⟨fun he => h2.ne' (hinj hmem hself he), ?_⟩
    rw [ref_hi h2, hd u u1 h1.1 h2 hu.2 (by linarith)]
    ring
  · have hmem : u ∈ Icc (u1 - w') (u1 + w') := ⟨by linarith, by linarith⟩
    refine ⟨fun he => h3.ne (hinj hmem hself he), ?_⟩
    rw [ref_lo (not_lt.mpr h3.le), hd u1 u hu.1 h3 h1.2 (by linarith)]
    ring

private theorem ref_arg {z : ℝ → ℂ} {a T : ℝ} {A : ℝ → ℝ → ℝ}
    (hA : LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} z z A) {u1 ε κ : ℝ} (hε : ∃ n : ℤ, ε = n)
    (hκ : ∃ j : ℤ, κ = j * π) (h1 : u1 ∈ Icc a T) {u : ℝ} (hu : u ∈ Icc a T) (hne : z u ≠ z u1) {φ : ℝ} {q : ℂ}
    (hφ : ArgOf φ q) (hq : q = z u - z u1 ∨ q = -(z u - z u1)) : ∃ n : ℤ, φ - ref A u1 ε κ u = n * π := by
  obtain ⟨n, hn⟩ := hε
  obtain ⟨j, hj⟩ := hκ
  have hne' : u ≠ u1 := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hne' with h | h
  · have hA' := hA.2 u1 u ⟨hu.1, h, h1.2⟩ (Ne.symm hne)
    obtain ⟨k, hk⟩ := argOf_sub hφ hA' (by
      rcases hq with hq | hq
      · right; rw [hq]; ring
      · left; rw [hq]; ring)
    refine ⟨k - n - j, ?_⟩
    rw [ref_lo (not_lt.mpr h.le), hn, hj]
    push_cast
    linear_combination hk
  · have hA' := hA.2 u u1 ⟨h1.1, h, hu.2⟩ hne
    obtain ⟨k, hk⟩ := argOf_sub hφ hA' (by
      rcases hq with hq | hq
      · left; rw [hq]
      · right; rw [hq]; ring)
    refine ⟨k - j, ?_⟩
    rw [ref_hi h, hj]
    push_cast
    linear_combination hk

private theorem ref_cont {z : ℝ → ℂ} {a T : ℝ} {A : ℝ → ℝ → ℝ}
    (hA : LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} z z A) {u1 ε κ : ℝ} (h1 : u1 ∈ Icc a T) :
    ContinuousOn (ref A u1 ε κ) {u | u ∈ Icc a T ∧ z u ≠ z u1} := by
  intro u hu
  have hne : u ≠ u1 := fun h => hu.2 (by rw [h])
  rcases lt_or_gt_of_ne hne with h | h
  · have hc : ContinuousOn (fun u' => A u1 u' + ε * π + κ) ({u | u ∈ Icc a T ∧ z u ≠ z u1} ∩ Iio u1) := by
      refine ((hA.1.comp (f := fun u' : ℝ => (u1, u')) (by fun_prop) fun u' hu' => ?_).add
        continuousOn_const).add continuousOn_const
      exact ⟨⟨hu'.1.1.1, hu'.2, h1.2⟩, Ne.symm hu'.1.2⟩
    refine (continuousWithinAt_inter (Iio_mem_nhds h)).mp ((hc u ⟨hu, h⟩).congr (fun u' hu' => ?_) ?_)
    · exact ref_lo (not_lt.mpr (le_of_lt hu'.2))
    · exact ref_lo (not_lt.mpr h.le)
  · have hc : ContinuousOn (fun u' => A u' u1 + κ) ({u | u ∈ Icc a T ∧ z u ≠ z u1} ∩ Ioi u1) := by
      refine (hA.1.comp (f := fun u' : ℝ => (u', u1)) (by fun_prop) fun u' hu' => ?_).add continuousOn_const
      exact ⟨⟨h1.1, hu'.2, hu'.1.1.2⟩, hu'.1.2⟩
    refine (continuousWithinAt_inter (Ioi_mem_nhds h)).mp ((hc u ⟨hu, h⟩).congr (fun u' hu' => ?_) ?_)
    · exact ref_hi hu'.2
    · exact ref_hi h

/-- A lift along `z`, seen from the point at the time `u1`, differs from the secant lift by a constant. -/
private theorem edge {z : ℝ → ℂ} {S : ℝ → ℝ → ℝ} (hP : 0 < P) (hl : Line P β z S) {a T : ℝ} (ha : 0 < a) (haT : a < T)
    {A : ℝ → ℝ → ℝ} (hA : LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} z z A) {κ0 w : ℝ} (hw : 0 < w)
    (hd : ∀ u v, a ≤ v → v < u → u ≤ T → u - v < w → A u v = S v u + κ0) {Tz : ℝ → ℝ}
    (hT : ∀ u v e D, u ∈ Icc a T → v ∈ Icc a T → u ≠ v → z u = z v → Arr z z S S u v e D → Tz v - Tz u = fullTurn * D)
    {u1 : ℝ} (h1 : u1 ∈ Icc a T) {ε κ : ℝ} (hε : ∃ n : ℤ, ε = n) (hκ : ∃ j : ℤ, κ = j * π) {ℓ σ : ℝ → ℝ}
    (hℓc : ContinuousOn ℓ {u | u ∈ Icc a T ∧ z u ≠ z u1})
    (hℓa : ∀ u ∈ Icc a T, z u ≠ z u1 → ∃ q : ℂ, ArgOf (ℓ u) q ∧ (q = z u - z u1 ∨ q = -(z u - z u1)))
    (hℓv : ∀ u ∈ Icc a T, z u = z u1 → ∃ v, Val z S (Tz u) (Icc a T) ℓ (σ u) (z u1) u v) (h1σ : σ u1 = ε)
    (hσ : ∀ u ∈ Icc a T, u ≠ u1 → z u = z u1 → σ u = sg z z S S u u1) :
    ∃ K : ℝ, ∀ u ∈ Icc a T, ∀ v v', Val z S (Tz u) (Icc a T) ℓ (σ u) (z u1) u v →
      Val z S (Tz u) (Icc a T) (ref A u1 ε κ) (σ u) (z u1) u v' → v - v' = K := by
  have hu1 : 0 < u1 := ha.trans_le h1.1
  refine row_same (I := Icc a T) ordConnected_Icc
    ⟨a, left_mem_Icc.mpr haT.le, T, right_mem_Icc.mpr haT.le, haT.ne⟩ hl.cont.continuousOn hℓc (ref_cont hA h1)
    (fun u hu hne => ?_) (fun u hu he => ⟨hℓv u hu he, ?_⟩)
  · obtain ⟨q, hq, hq'⟩ := hℓa u hu hne
    exact ref_arg hA hε hκ h1 hu hne hq hq'
  · by_cases huu : u = u1
    · subst huu
      rw [h1σ]
      exact ⟨_, ref_diag hl ha hw hd h1 (Tz u) ε κ⟩
    · have hu0 : 0 < u := ha.trans_le hu.1
      rw [hσ u hu huu he]
      rcases lt_or_gt_of_ne huu with h | h
      · obtain ⟨v, -, g⟩ := self_val hP hl ha hA hT hu.1 h h1.2
        exact ⟨_, ref_col ε κ h (val_sig g (fun _ => (sg_symm hP hl hu0 hu1 huu he).symm))⟩
      · obtain ⟨v, g, -⟩ := self_val hP hl ha hA hT h1.1 h hu.2
        exact ⟨_, ref_row ε κ h g⟩

/-! ## The potential, the meetings and the edges -/

/-- The numbers of `pot`: a meeting changes them by its `D` full turns. -/
private def Pot (β : ℝ) (x y : ℝ → ℂ) (Sx Sy : ℝ → ℝ → ℝ) (t0 t1 : ℝ) (T : Bool → ℝ → ℝ) : Prop :=
  ∀ (i j : Bool × ℤ) (s t : ℝ) (e : Side) (D : ℤ), Adm β (i.2 - j.2) → 0 < s → 0 < t →
    (i.1 = true → s ∈ Icc t0 t1) → (j.1 = true → t ∈ Icc t0 t1) → i ≠ j ∨ s ≠ t → cv x y i s = cv x y j t →
    Arr (cv x y i) (cv x y j) (sl Sx Sy i) (sl Sx Sy j) s t e D → T j.1 t - T i.1 s = fullTurn * D

private theorem cv_x (n : ℤ) : cv x y (false, n) = up n x := rfl
private theorem cv_y (n : ℤ) : cv x y (true, n) = up n y := rfl
private theorem sl_x (n : ℤ) : sl Sx Sy (false, n) = Sx := rfl
private theorem sl_y (n : ℤ) : sl Sx Sy (true, n) = Sy := rfl

private theorem pot_xy {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (htm : t ∈ Icc t0 t1) (he : up n x s = y t) {e : Side} {D : ℤ}
    (hA : Arr (up n x) y Sx Sy s t e D) : Tf true t - Tf false s = fullTurn * D := by
  refine hTf (false, n) (true, 0) s t e D (by simpa using hn) hs ht (by simp) (fun _ => htm) (Or.inl (by simp)) ?_ ?_
  · rw [cv_x, cv_y, up_zero]
    exact he
  · rw [cv_x, cv_y, up_zero, sl_x, sl_y]
    exact hA

private theorem pot_xx {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hne : n ≠ 0 ∨ s ≠ t) (he : up n x s = x t) {e : Side} {D : ℤ}
    (hA : Arr (up n x) x Sx Sx s t e D) : Tf false t - Tf false s = fullTurn * D := by
  refine hTf (false, n) (false, 0) s t e D (by simpa using hn) hs ht (by simp) (by simp)
    (hne.imp (fun h hh => h (Prod.mk.inj hh).2) id) ?_ ?_
  · rw [cv_x, cv_x, up_zero]
    exact he
  · rw [cv_x, cv_x, up_zero, sl_x, sl_x]
    exact hA

private theorem pot_yy {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf) {n : ℤ} (hn : Adm β n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsm : s ∈ Icc t0 t1) (htm : t ∈ Icc t0 t1) (hne : n ≠ 0 ∨ s ≠ t)
    (he : up n y s = y t) {e : Side} {D : ℤ} (hA : Arr (up n y) y Sy Sy s t e D) :
    Tf true t - Tf true s = fullTurn * D := by
  refine hTf (true, n) (true, 0) s t e D (by simpa using hn) hs ht (fun _ => hsm) (fun _ => htm)
    (hne.imp (fun h hh => h (Prod.mk.inj hh).2) id) ?_ ?_
  · rw [cv_y, cv_y, up_zero]
    exact he
  · rw [cv_y, cv_y, up_zero, sl_y, sl_y]
    exact hA

/-- Every meeting of `up n x` and `y` with the time of `y` in `[t0, t1]` has two sides. -/
private theorem meet_any (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ}
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {n : ℤ} (hn : Adm β n) {s t : ℝ} (hs : 0 < s)
    (htm : t ∈ Icc t0 t1) (hst : up n x s = y t) :
    ∃ e D, ((t = t1 ∧ Meet (up n x) y Sx Sy s t e D) ∨ Touch (up n x) y Sx Sy s t e D) ∧
      Meet (up n x) y Sx Sy s t e D := by
  have ht : 0 < t := h0.ht.trans_le htm.1
  have hO := h.rule n hn
  have ha := sec_up n (h.lx.sec s hs)
  have hb := h.ly.sec t ht
  rcases htm.2.lt_or_eq with h2 | h2
  · have hc := h1.contacts n s t hn hs htm.1 h2 hst
    obtain ⟨e, D, hA⟩ := ((hO s t hs ht hst).2 hc.1).1.ex
    have htc := touch_of h.pos hs ht ha hb hO hst hc.1 hA (hc.2 e D hA)
    exact ⟨e, D, Or.inr htc, htc.toMeet⟩
  · have hc : ¬Bef (up n x) y s t := by
      subst h2
      exact h1.last n s hn hs hst
    obtain ⟨e, D, hA⟩ := ((hO s t hs ht hst).2 hc).1.ex
    have hl : Low (up n x) y s t := by
      have := low_of h (i := (false, n)) (j := (true, 0)) (by simpa using hn) hs ht
        (by rw [cv_x, cv_y, up_zero]; exact hst) (by rw [cv_x, cv_y, up_zero]; exact hc)
      rwa [cv_x, cv_y, up_zero] at this
    have hme := meet_of h.pos hs ht ha hb hO hst hc hl hA
    exact ⟨e, D, Or.inl ⟨h2, hme⟩, hme⟩

/-- The two values of the lift of `up n x - y` at a point of the rectangle. -/
private theorem lval (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ}
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf) {n : ℤ}
    (hn : Adm β n) {a T : ℝ} (ha : 0 < a) (haT : a < T) {F : ℝ → ℝ → ℝ}
    (hF : LiftOn (Icc a T ×ˢ Icc t0 t1) (up n x) y F) {s t : ℝ} (hsm : s ∈ Icc a T) (htm : t ∈ Icc t0 t1) :
    ∃ v, Val (up n x) Sx (Tf false s) (Icc a T) (fun u => F u t) (sg (up n x) y Sx Sy s t) (y t) s v ∧
      Val y Sy (Tf true t) (Icc t0 t1) (fun u => F s u) (-sg (up n x) y Sx Sy s t) (up n x s) t v := by
  have hs : 0 < s := ha.trans_le hsm.1
  have ht : 0 < t := h0.ht.trans_le htm.1
  refine val_ex haT h1.ht hsm htm (sec_up n (h.lx.sec s hs)) (h.ly.sec t ht) hF (fun he => ?_)
  obtain ⟨e, D, h2, h3⟩ := meet_any h h0 h1 hn hs htm he
  exact ⟨e, D, sg_eq (sec_up n (h.lx.sec s hs)) (h.ly.sec t ht) he h3.arr,
    pot_xy hTf hn hs ht htm he h3.arr, h2⟩

/-- A row of the lift through a meeting at the times `s`, `t`: it is the secant lift of `x` seen from `x s`. -/
private theorem edgeX (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ}
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) {A : ℝ → ℝ → ℝ}
    (hA : LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} x x A) {κ0 w : ℝ} (hw : 0 < w)
    (hd : ∀ u v, a ≤ v → v < u → u ≤ T → u - v < w → A u v = Sx v u + κ0) {n : ℤ} (hn : Adm β n)
    {F : ℝ → ℝ → ℝ} (hF : LiftOn (Icc a T ×ˢ Icc t0 t1) (up n x) y F) {s t : ℝ} (hs : a < s) (hsT : s < T)
    (htm : t ∈ Icc t0 t1) (hst : up n x s = y t) {e : Side} {D : ℤ} (hArr : Arr (up n x) y Sx Sy s t e D)
    (hfix : F T t = A T s) (hne : x T ≠ x s)
    (hbet : ∀ (u : ℝ) (e' : Side) (D' : ℤ) (e'' : Side) (D'' : ℤ), a ≤ u → u ≠ s → up n x u = y t →
      Arr (up n x) (up n x) Sx Sx u s e' D' → Arr (up n x) y Sx Sy u t e'' D'' → e' = e'') :
    (∀ u ∈ Icc a T, s < u → ∀ w v,
      Val x Sx (Tf false u) (Icc a T) (fun u' => A u' s) (sg x x Sx Sx u s) (x s) u w →
      Val (up n x) Sx (Tf false u) (Icc a T) (fun u' => F u' t) (sg (up n x) y Sx Sy u t) (y t) u v → v = w) ∧
    (∀ u ∈ Icc a T, u < s → ∀ w v,
      Val x Sx (Tf false u) (Icc a T) (fun v' => A s v') (-sg x x Sx Sx s u) (x s) u w →
      Val (up n x) Sx (Tf false u) (Icc a T) (fun u' => F u' t) (sg (up n x) y Sx Sy u t) (y t) u v →
      v = w + e.sign * π) ∧
    (∀ v, Val (up n x) Sx (Tf false s) (Icc a T) (fun u' => F u' t) (sg (up n x) y Sx Sy s t) (y t) s v →
      v = Tf false s + κ0 + e.sign * π / 2) := by
  have hs0 : 0 < s := ha.trans hs
  have ht : 0 < t := h0.ht.trans_le htm.1
  have h1s : s ∈ Icc a T := ⟨hs.le, hsT.le⟩
  have hsec : ∀ u, a ≤ u → Sec x Sx u := fun u hu => h.lx.sec u (ha.trans_le hu)
  have hy : y t = deck n (x s) := hst.symm
  have hmem : ∀ u, up n x u = y t ↔ x u = x s := fun u => by
    rw [hy]
    exact deck_inj n
  have hconv : ∀ (Tc σ u v : ℝ) (ℓ : ℝ → ℝ), Val (up n x) Sx Tc (Icc a T) ℓ σ (y t) u v
      ↔ Val x Sx Tc (Icc a T) ℓ σ (x s) u v := fun Tc σ u v ℓ => by
    rw [hy]
    exact val_up n
  have hT : ∀ u v e D, u ∈ Icc a T → v ∈ Icc a T → u ≠ v → x u = x v → Arr x x Sx Sx u v e D →
      Tf false v - Tf false u = fullTurn * D := fun u v e D hu hv huv he hA' =>
    pot_xx hTf (n := 0) (Or.inl rfl) (ha.trans_le hu.1) (ha.trans_le hv.1) (Or.inr huv)
      (by rw [up_zero]; exact he) (by rw [up_zero]; exact hA')
  have hsig : ∀ u ∈ Icc a T, u ≠ s → x u = x s → sg (up n x) y Sx Sy u t = sg x x Sx Sx u s := by
    intro u hu hus he
    have hu0 : 0 < u := ha.trans_le hu.1
    have hut : up n x u = y t := (hmem u).mpr he
    obtain ⟨e', D', -, hme⟩ := meet_any h h0 h1 hn hu0 htm hut
    obtain ⟨e'', D'', htc, -⟩ := self_touch h.pos h.lx (m := 0) (Or.inl rfl) hu0 hs0 (Or.inr hus) (by simp [deck, he])
    rw [up_zero] at htc
    have := hbet u e'' D'' e' D' hu.1 hus hut (arr_up n htc.arr) hme.arr
    rw [sg_eq (sec_up n (hsec u hu.1)) (h.ly.sec t ht) hut hme.arr,
      sg_eq (hsec u hu.1) (hsec s hs.le) he htc.arr, this]
  have hσs : sg (up n x) y Sx Sy s t = e.sign :=
    sg_eq (sec_up n (hsec s hs.le)) (h.ly.sec t ht) hst hArr
  have hcont : ContinuousOn (fun u => F u t) {u | u ∈ Icc a T ∧ x u ≠ x s} := by
    refine hF.1.comp (f := fun u : ℝ => (u, t)) (by fun_prop) fun u hu => ?_
    exact ⟨⟨hu.1, htm⟩, fun hh => hu.2 ((hmem u).mp hh)⟩
  obtain ⟨K, hK⟩ := edge h.pos h.lx ha haT hA hw hd hT h1s (ε := e.sign) (κ := 0)
    (ℓ := fun u => F u t) (σ := fun u => sg (up n x) y Sx Sy u t)
    (by cases e; exacts [⟨-1, by simp [Side.sign]⟩, ⟨1, by simp [Side.sign]⟩]) ⟨0, by simp⟩ hcont
    (fun u hu hne' => ⟨up n x u - y t, hF.2 u t ⟨hu, htm⟩ (fun hh => hne' ((hmem u).mp hh)), Or.inl (by
      rw [hy]
      unfold up deck
      ring)⟩)
    (fun u hu he => by
      obtain ⟨v, g, -⟩ := lval h h0 h1 hTf hn ha haT hF hu htm
      exact ⟨v, (hconv _ _ _ _ _).mp g⟩)
    hσs hsig
  have hK0 : K = 0 := by
    have hTmem : T ∈ Icc a T := right_mem_Icc.mpr haT.le
    have g1 : Val x Sx (Tf false T) (Icc a T) (fun u => F u t) (sg (up n x) y Sx Sy T t) (x s) T (F T t) :=
      Or.inl ⟨hne, rfl⟩
    have g2 : Val x Sx (Tf false T) (Icc a T) (ref A s e.sign 0) (sg (up n x) y Sx Sy T t) (x s) T
        (ref A s e.sign 0 T) := Or.inl ⟨hne, rfl⟩
    have := hK T hTmem _ _ g1 g2
    rw [ref_hi hsT, hfix] at this
    linarith
  refine ⟨fun u hu hsu w v g1 g2 => ?_, fun u hu hus w v g1 g2 => ?_, fun v g => ?_⟩
  · have g1' := val_sig (σ' := sg (up n x) y Sx Sy u t) g1 (fun he => (hsig u hu hsu.ne' he).symm)
    have := hK u hu _ _ ((hconv _ _ _ _ _).mp g2) (ref_row e.sign 0 hsu g1')
    linarith
  · have g1' := val_sig (σ' := sg (up n x) y Sx Sy u t) g1 (fun he => by
      rw [hsig u hu hus.ne he]
      exact (sg_symm h.pos h.lx (ha.trans_le hu.1) hs0 hus.ne he).symm)
    have := hK u hu _ _ ((hconv _ _ _ _ _).mp g2) (ref_col e.sign 0 hus g1')
    linarith
  · have g2 := ref_diag h.lx ha hw hd h1s (Tf false s) e.sign 0
    have := hK s h1s _ _ ((hconv _ _ _ _ _).mp g)
      (val_sig (σ' := sg (up n x) y Sx Sy s t) g2 (fun _ => hσs.symm))
    linarith

/-- A column of the lift through a meeting at an end `t'` of the times of `y`: it is the secant lift of `y`
seen from `y t'`. -/
private theorem edgeY (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ}
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) {Tf : Bool → ℝ → ℝ} (hTf : Pot β x y Sx Sy t0 t1 Tf)
    {a T : ℝ} (ha : 0 < a) (haT : a < T) {B : ℝ → ℝ → ℝ}
    (hB : LiftOn {p : ℝ × ℝ | t0 ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ t1} y y B) {w : ℝ} (hw : 0 < w)
    (hd : ∀ u v, t0 ≤ v → v < u → u ≤ t1 → u - v < w → B u v = Sy v u + 0) {n : ℤ} (hn : Adm β n)
    {F : ℝ → ℝ → ℝ} (hF : LiftOn (Icc a T ×ˢ Icc t0 t1) (up n x) y F) {s t' : ℝ} (hsm : s ∈ Icc a T)
    (htm : t' ∈ Icc t0 t1) (hst : up n x s = y t') {e : Side} {D : ℤ} (hArr : Arr (up n x) y Sx Sy s t' e D)
    {j : ℤ}
    (hfix : ∀ v, Val (up n x) Sx (Tf false s) (Icc a T) (fun u' => F u' t') (sg (up n x) y Sx Sy s t') (y t') s v →
      v = Tf false s + fullTurn * j + e.sign * π / 2)
    (hbet : ∀ (u : ℝ) (e' : Side) (D' : ℤ) (e'' : Side) (D'' : ℤ), u ∈ Icc t0 t1 → u ≠ t' → up n x s = y u →
      Arr y (up n x) Sy Sx u s e' D' → Arr y y Sy Sy u t' e'' D'' → e' = e'') :
    ∀ u ∈ Icc t0 t1, ∀ v v',
      Val y Sy (Tf true u) (Icc t0 t1) (fun u' => F s u') (-sg (up n x) y Sx Sy s u) (y t') u v →
      Val y Sy (Tf true u) (Icc t0 t1) (ref B t' (-e.sign) (e.sign * π - fullTurn * D + fullTurn * j))
        (-sg (up n x) y Sx Sy s u) (y t') u v' → v = v' := by
  have hs0 : 0 < s := ha.trans_le hsm.1
  have ht' : 0 < t' := h0.ht.trans_le htm.1
  have hsec : ∀ u, t0 ≤ u → Sec y Sy u := fun u hu => h.ly.sec u (h0.ht.trans_le hu)
  have hsx := sec_up n (h.lx.sec s hs0)
  have hT : ∀ u v e D, u ∈ Icc t0 t1 → v ∈ Icc t0 t1 → u ≠ v → y u = y v → Arr y y Sy Sy u v e D →
      Tf true v - Tf true u = fullTurn * D := fun u v e D hu hv huv he hA' =>
    pot_yy hTf (n := 0) (Or.inl rfl) (h0.ht.trans_le hu.1) (h0.ht.trans_le hv.1) hu hv (Or.inr huv)
      (by rw [up_zero]; exact he) (by rw [up_zero]; exact hA')
  have hσ' : -sg (up n x) y Sx Sy s t' = -e.sign := by
    rw [sg_eq hsx (hsec t' htm.1) hst hArr]
  have hsig : ∀ u ∈ Icc t0 t1, u ≠ t' → y u = y t' → -sg (up n x) y Sx Sy s u = sg y y Sy Sy u t' := by
    intro u hu hut he
    have hu0 : 0 < u := h0.ht.trans_le hu.1
    have hsu : up n x s = y u := hst.trans he.symm
    obtain ⟨e', D', -, hme⟩ := meet_any h h0 h1 hn hs0 hu hsu
    obtain ⟨e'', D'', htc, -⟩ := self_touch h.pos h.ly (m := 0) (Or.inl rfl) hu0 ht' (Or.inr hut) (by simp [deck, he])
    rw [up_zero] at htc
    have := hbet u e'.opp (-D') e'' D'' hu hut hsu hme.back htc.arr
    rw [sg_eq hsx (hsec u hu.1) hsu hme.arr, sg_eq (hsec u hu.1) (hsec t' htm.1) he htc.arr, ← this, opp_sign]
  have hcont : ContinuousOn (fun u => F s u) {u | u ∈ Icc t0 t1 ∧ y u ≠ y t'} := by
    refine hF.1.comp (f := fun u : ℝ => (s, u)) (by fun_prop) fun u hu => ?_
    exact ⟨⟨hsm, hu.1⟩, fun hh => hu.2 (hh.symm.trans hst)⟩
  have hκ : ∃ k : ℤ, e.sign * π - fullTurn * D + fullTurn * j = k * π := by
    cases e
    · exact ⟨-1 - 2 * D + 2 * j, by simp only [Side.sign, fullTurn]; push_cast; ring⟩
    · exact ⟨1 - 2 * D + 2 * j, by simp only [Side.sign, fullTurn]; push_cast; ring⟩
  obtain ⟨K, hK⟩ := edge h.pos h.ly h0.ht h1.ht hB hw hd hT htm (ε := -e.sign)
    (κ := e.sign * π - fullTurn * D + fullTurn * j)
    (ℓ := fun u => F s u) (σ := fun u => -sg (up n x) y Sx Sy s u)
    (by cases e; exacts [⟨1, by simp [Side.sign]⟩, ⟨-1, by simp [Side.sign]⟩]) hκ hcont
    (fun u hu hne' => ⟨up n x s - y u, hF.2 s u ⟨hsm, hu⟩ (fun hh => hne' (hh.symm.trans hst)), Or.inr (by
      rw [hst]
      ring)⟩)
    (fun u hu he => by
      obtain ⟨v, -, g⟩ := lval h h0 h1 hTf hn ha haT hF hsm hu
      rw [hst] at g
      exact ⟨v, g⟩)
    hσ' hsig
  have hK0 : K = 0 := by
    obtain ⟨v, g, g'⟩ := lval h h0 h1 hTf hn ha haT hF hsm htm
    have hv := hfix v g
    rw [hst] at g'
    have g2 := ref_diag h.ly h0.ht hw hd htm (Tf true t') (-e.sign) (e.sign * π - fullTurn * D + fullTurn * j)
    have := hK t' htm _ _ g' (val_sig (σ' := -sg (up n x) y Sx Sy s t') g2 (fun _ => hσ'.symm))
    have hp := pot_xy hTf hn hs0 ht' htm hst hArr
    rw [← this, hv]
    linear_combination (-1 : ℝ) * hp
  intro u hu v v' g g'
  have := hK u hu v v' g g'
  linarith

/-! ## There is no event -/

/-- The numbers of the case of another lift. -/
private theorem numbers {P β d0 d1 μ ε σ δ : ℝ} {d : Bool} (_hP : 0 < P) (hβ : 0 ≤ β) (hε : ε = 1 ∨ ε = -1)
    (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < ε * d0) (hsmall : ε * d0 ≤ P / 2) (h1 : |d1| < P / 2)
    (hm : μ = σ ∨ 2 * P ≤ σ * (μ * (P + β))) (hd1 : d1 = d0 + μ * (P + β) + P * δ)
    (hδ : (d = true ∧ δ = (-σ - ε) / 2) ∨ (d = false ∧ δ = (σ - ε) / 2)) :
    d = true ∧ μ = ε ∧ δ = -ε ∧ β < P / 2 := by
  have hK : P ≤ σ * (μ * (P + β)) := by
    rcases hm with rfl | hm
    · rcases hσ with rfl | rfl <;> linarith
    · linarith
  rw [abs_lt, hd1] at h1
  obtain ⟨h1, h2⟩ := h1
  rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hδ with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
  all_goals rcases hm with rfl | hm
  all_goals first
    | (exfalso; linarith)
    | exact ⟨hd, rfl, by ring, by linarith⟩

private theorem end_all (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ}
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) : False := by
  have hs0 := h0.hs
  have ht0 := h0.ht
  have ht01 := h1.ht
  have hs1 := h1.hs
  have ht1 : 0 < t1 := ht0.trans ht01
  have hmem0 : t0 ∈ Icc t0 t1 := left_mem_Icc.mpr ht01.le
  have hmem1 : t1 ∈ Icc t0 t1 := right_mem_Icc.mpr ht01.le
  have h00 : Adm β 0 := Or.inl rfl
  -- the start `a` and the far time `T` of `x`
  obtain ⟨a, ha, has0, has1⟩ : ∃ a : ℝ, 0 < a ∧ a < s0 ∧ a < s1 := by
    refine ⟨min s0 s1 / 2, half_pos (lt_min hs0 hs1), ?_, ?_⟩
    · exact (half_lt_self (lt_min hs0 hs1)).trans_le (min_le_left _ _)
    · exact (half_lt_self (lt_min hs0 hs1)).trans_le (min_le_right _ _)
  have hyre : Continuous fun t => |(y t).re| := (Complex.continuous_re.comp h.ly.cont).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t0) (b := t1)).bddAbove_image hyre.continuousOn
  obtain ⟨T, d, hTN, hTfar, hdt, hdf⟩ := far_of h.lx.cont h.lx.esc a M (max s0 s1)
  have hs0T : s0 < T := (le_max_left _ _).trans_lt hTN
  have hs1T : s1 < T := (le_max_right _ _).trans_lt hTN
  have haT : a < T := has0.trans hs0T
  have hs0m : s0 ∈ Icc a T := ⟨has0.le, hs0T.le⟩
  have hs1m : s1 ∈ Icc a T := ⟨has1.le, hs1T.le⟩
  have hyT : ∀ t ∈ Icc t0 t1, if d then (y t).re < (x T).re else (x T).re < (y t).re := by
    intro t ht
    have h2 : |(y t).re| ≤ M := hM (mem_image_of_mem _ ht)
    have h3 := abs_le.mp h2
    cases d
    · simp only [Bool.false_eq_true, ite_false]
      linarith [hdf rfl, h3.1]
    · simp only [ite_true]
      linarith [hdt rfl, h3.2]
  have hfarne : ∀ s ∈ Ico a T, (x s).re ≠ (x T).re := by
    intro s hs
    have := hTfar.2 s hs
    cases d
    · simp only [Bool.false_eq_true, ite_false] at this
      exact this.ne'
    · simp only [ite_true] at this
      exact this.ne
  -- the potential and the lifts
  obtain ⟨Tf, hTf⟩ : ∃ Tf, Pot β x y Sx Sy t0 t1 Tf := pot h h0 h1
  obtain ⟨F0, hF0, hF0T⟩ := rect_lift h h0 h1 h00 ha hTfar hyT
  obtain ⟨Fm, hFm, hFmT, hFm0⟩ : ∃ Fm : ℝ → ℝ → ℝ, LiftOn (Icc a T ×ˢ Icc t0 t1) (up m x) y Fm ∧
      (∀ t ∈ Icc t0 t1, Fm T t = nrm (up m x T - y t)) ∧ (m = 0 → Fm = F0) := by
    by_cases hm : m = 0
    · subst hm
      exact ⟨F0, hF0, hF0T, fun _ => rfl⟩
    · obtain ⟨F, hF, hFT⟩ := rect_lift h h0 h1 h1.adm ha hTfar hyT
      exact ⟨F, hF, hFT, fun hh => absurd hh hm⟩
  obtain ⟨A0, hA0, w, hw, hd0⟩ := self_lift h.pos h.lx ha haT
  obtain ⟨q, hq⟩ := self_far hTfar h.lx.cont hA0
  obtain ⟨A, hA, κx, hκx, hd, hAT⟩ : ∃ A : ℝ → ℝ → ℝ, LiftOn {p : ℝ × ℝ | a ≤ p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T} x x A ∧
      ∃ κx : ℝ, κx = fullTurn * ((-q : ℤ) : ℝ) ∧
        (∀ u v, a ≤ v → v < u → u ≤ T → u - v < w → A u v = Sx v u + κx) ∧
        ∀ v ∈ Ico a T, A T v = nrm (x T - x v) := by
    refine ⟨_, liftOn_add hA0 (-q), _, rfl, fun u v h2 h3 h4 h5 => ?_, fun v hv => ?_⟩
    · rw [hd0 u v h2 h3 h4 h5]
    · show A0 T v + fullTurn * ((-q : ℤ) : ℝ) = _
      rw [hq v hv]
      push_cast
      ring
  obtain ⟨B, hB, wB, hwB, hdB⟩ := self_lift h.pos h.ly ht0 ht01
  have hdB' : ∀ u v, t0 ≤ v → v < u → u ≤ t1 → u - v < wB → B u v = Sy v u + 0 := fun u v h2 h3 h4 h5 => by
    rw [hdB u v h2 h3 h4 h5, add_zero]
  have hTx : ∀ u v e D, u ∈ Icc a T → v ∈ Icc a T → u ≠ v → x u = x v → Arr x x Sx Sx u v e D →
      Tf false v - Tf false u = fullTurn * D := fun u v e D hu hv huv he hA' =>
    pot_xx hTf (n := 0) h00 (ha.trans_le hu.1) (ha.trans_le hv.1) (Or.inr huv)
      (by rw [up_zero]; exact he) (by rw [up_zero]; exact hA')
  have hTy : ∀ u v e D, u ∈ Icc t0 t1 → v ∈ Icc t0 t1 → u ≠ v → y u = y v → Arr y y Sy Sy u v e D →
      Tf true v - Tf true u = fullTurn * D := fun u v e D hu hv huv he hA' =>
    pot_yy hTf (n := 0) h00 (ht0.trans_le hu.1) (ht0.trans_le hv.1) hu hv (Or.inr huv)
      (by rw [up_zero]; exact he) (by rw [up_zero]; exact hA')
  -- the two rows through the two meetings
  have hst0 : up 0 x s0 = y t0 := by
    rw [up_zero]
    exact h0.meet
  have hst1 : up m x s1 = y t1 := h1.meet
  have harr0 : Arr (up 0 x) y Sx Sy s0 t0 e0 D0 := by
    rw [up_zero]
    exact h0.arr
  have hne0 : x T ≠ x s0 := fun hh => hfarne s0 ⟨has0.le, hs0T⟩ (by rw [hh])
  have hne1 : x T ≠ x s1 := fun hh => hfarne s1 ⟨has1.le, hs1T⟩ (by rw [hh])
  have hfix0 : F0 T t0 = A T s0 := by
    rw [hF0T t0 hmem0, hAT s0 ⟨has0.le, hs0T⟩, up_zero, h0.meet]
  have hfix1 : Fm T t1 = A T s1 := by
    rw [hFmT t1 hmem1, hAT s1 ⟨has1.le, hs1T⟩, ← hst1]
    congr 1
    unfold up deck
    ring
  obtain ⟨E1hi, E1lo, E1mid⟩ := edgeX h h0 h1 hTf ha haT hA hw hd h00 hF0 has0 hs0T hmem0 hst0 harr0 hfix0 hne0
    (fun u e' D' e'' D'' hu hus hc hA' hB' => by
      rw [up_zero] at hc hA' hB'
      exact between0 h h0 h1 (k := (false, 0)) h00 (ha.trans_le hu) (by simp) (Or.inr hus)
        (by rw [cv_x, up_zero]; exact hc) (by rw [cv_x, up_zero, sl_x]; exact hA')
        (by rw [cv_x, up_zero, sl_x]; exact hB'))
  obtain ⟨E3hi, E3lo, E3mid⟩ := edgeX h h0 h1 hTf ha haT hA hw hd h1.adm hFm has1 hs1T hmem1 hst1 h1.arr hfix1 hne1
    (fun u e' D' e'' D'' hu hus hc hA' hB' =>
      between1 h h0 h1 (k := (false, m)) h1.adm (ha.trans_le hu) (by simp) (Or.inr hus) hc hA' hB')
  -- the two columns
  have E2 := edgeY h h0 h1 hTf ha haT hB hwB hdB' h00 hF0 hs0m hmem0 hst0 harr0 (j := -q)
    (fun v g => by rw [E1mid v g, hκx])
    (fun u e' D' e'' D'' hu hut hc hA' hB' => by
      rw [up_zero] at hc hA'
      have hu' : t0 < u := lt_of_le_of_ne hu.1 (Ne.symm hut)
      exact between0 h h0 h1 (k := (true, 0)) h00 (ht0.trans hu') (fun _ => ⟨hu', hu.2⟩) (Or.inl (by simp))
        (by rw [cv_y, up_zero]; exact hc.symm.trans h0.meet) (by rw [cv_y, up_zero, sl_y]; exact hA')
        (by rw [cv_y, up_zero, sl_y]; exact hB'))
  have E4 := edgeY h h0 h1 hTf ha haT hB hwB hdB' h1.adm hFm hs1m hmem1 hst1 h1.arr (j := -q)
    (fun v g => by rw [E3mid v g, hκx])
    (fun u e' D' e'' D'' hu hut hc hA' hB' => by
      have hu' : u < t1 := lt_of_le_of_ne hu.2 hut
      exact between1 h h0 h1 (k := (true, 0)) h00 (ht0.trans_le hu.1) (fun _ => ⟨hu.1, hu'⟩) (Or.inl (by simp))
        (by rw [cv_y, up_zero]; exact hc.symm.trans hst1) (by rw [cv_y, up_zero, sl_y]; exact hA')
        (by rw [cv_y, up_zero, sl_y]; exact hB'))
  rw [← hκx] at E2 E4
  -- the values of the two columns at the far corners
  obtain ⟨Bh, gB1, gB2⟩ := self_val h.pos h.ly ht0 hB hTy (le_refl t0) ht01 (le_refl t1)
  have hsgB : y t1 = y t0 → -sg y y Sy Sy t1 t0 = sg y y Sy Sy t0 t1 := fun he =>
    (sg_symm h.pos h.ly ht0 ht1 ht01.ne he.symm).symm
  have C01 : ∀ v, Val (up 0 x) Sx (Tf false s0) (Icc a T) (fun u => F0 u t1) (sg (up 0 x) y Sx Sy s0 t1) (y t1) s0 v →
      Val y Sy (Tf true t1) (Icc t0 t1) (fun u => F0 s0 u) (-sg (up 0 x) y Sx Sy s0 t1) (y t0) t1 v →
      v = Bh + (e0.sign * π - fullTurn * D0 + κx) := by
    intro v _ g
    refine E2 t1 hmem1 v _ g (val_sig (σ' := -sg (up 0 x) y Sx Sy s0 t1) (ref_row _ _ ht01 gB1) (fun he => ?_))
    have hu : up 0 x s0 = y t1 := hst0.trans he.symm
    obtain ⟨e, D, -, hme⟩ := meet_any h h0 h1 h00 hs0 hmem1 hu
    obtain ⟨e', D', htc, -⟩ := self_touch h.pos h.ly (m := 0) h00 ht1 ht0 (Or.inr ht01.ne') (by simp [deck, he])
    rw [up_zero] at htc
    have h2 : e.opp = e' := by
      refine between0 h h0 h1 (k := (true, 0)) h00 ht1 (fun _ => ⟨ht01, le_refl _⟩) (Or.inl (by simp))
        (u := t1) (by rw [cv_y, up_zero]; exact he) (D := -D) (D' := D') ?_ ?_
      · rw [cv_y, up_zero, sl_y]
        have := hme.back
        rwa [up_zero] at this
      · rw [cv_y, up_zero, sl_y]
        exact htc.arr
    rw [sg_eq (h.ly.sec t1 ht1) (h.ly.sec t0 ht0) he htc.arr,
      sg_eq (sec_up 0 (h.lx.sec s0 hs0)) (h.ly.sec t1 ht1) hu hme.arr, ← h2, opp_sign]
  have C10 : ∀ v, Val y Sy (Tf true t0) (Icc t0 t1) (fun u => Fm s1 u) (-sg (up m x) y Sx Sy s1 t0) (y t1) t0 v →
      v = Bh - fullTurn * D1 + κx := by
    intro v g
    have g' := val_sig (σ' := -sg (up m x) y Sx Sy s1 t0) (ref_col (-e1.sign)
      (e1.sign * π - fullTurn * D1 + κx) ht01 gB2) (fun he => ?_)
    · rw [E4 t0 hmem0 v _ g g']
      ring
    have hu : up m x s1 = y t0 := hst1.trans he.symm
    obtain ⟨e, D, -, hme⟩ := meet_any h h0 h1 h1.adm hs1 hmem0 hu
    obtain ⟨e', D', htc, -⟩ := self_touch h.pos h.ly (m := 0) h00 ht0 ht1 (Or.inr ht01.ne) (by simp [deck, he])
    rw [up_zero] at htc
    have h2 : e.opp = e' := by
      refine between1 h h0 h1 (k := (true, 0)) h00 ht0 (fun _ => ⟨le_refl _, ht01⟩) (Or.inl (by simp))
        (u := t0) (by rw [cv_y, up_zero]; exact he) (D := -D) (D' := D') ?_ ?_
      · rw [cv_y, up_zero, sl_y]
        exact hme.back
      · rw [cv_y, up_zero, sl_y]
        exact htc.arr
    rw [sg_symm h.pos h.ly ht1 ht0 ht01.ne' he.symm, neg_neg, sg_eq (h.ly.sec t0 ht0) (h.ly.sec t1 ht1) he htc.arr,
      sg_eq (sec_up m (h.lx.sec s1 hs1)) (h.ly.sec t0 ht0) hu hme.arr, ← h2, opp_sign]
  -- the values of the two rows at the far corners
  have hxx : ∀ u v, v < u → a ≤ v → u ≤ T → ∃ w,
      Val x Sx (Tf false u) (Icc a T) (fun u' => A u' v) (sg x x Sx Sx u v) (x v) u w ∧
      Val x Sx (Tf false v) (Icc a T) (fun v' => A u v') (-sg x x Sx Sx u v) (x u) v w :=
    fun u v huv hv hu => self_val h.pos h.lx ha hA hTx hv huv hu
  obtain ⟨v10, r10, c10⟩ := lval h h0 h1 hTf h1.adm ha haT hFm hs1m hmem0
  obtain ⟨v01, r01, c01⟩ := lval h h0 h1 hTf h00 ha haT hF0 hs0m hmem1
  rw [hst1] at c10
  rw [hst0] at c01
  have h10 := C10 v10 c10
  have h01 := C01 v01 r01 c01
  have he1 : e1.sign = 1 ∨ e1.sign = -1 := by cases e1 <;> simp [Side.sign]
  have he0 : e0.sign = 1 ∨ e0.sign = -1 := by cases e0 <;> simp [Side.sign]
  have hd1abs : |c + m * (P + β) + P * D1| < P / 2 := by
    rw [abs_lt]
    have h2 := h1.low
    have h3 := h1.high
    have h4 := h.pos
    rcases he1 with h5 | h5 <;> rw [h5] at h2 h3 <;> constructor <;> linarith
  by_cases hm : m = 0
  · subst hm
    obtain rfl := hFm0 rfl
    have hne : s1 = s0 ∨ s0 < s1 ∨ s1 < s0 := by
      rcases lt_trichotomy s0 s1 with h2 | h2 | h2
      exacts [Or.inr (Or.inl h2), Or.inl h2.symm, Or.inr (Or.inr h2)]
    have hfin : ∀ δ : ℝ, (D1 : ℝ) = D0 + δ → (δ = (e1.sign - e0.sign) / 2 ∨ δ = -e0.sign) → False := by
      intro δ hD hδ
      have h2 := h1.low
      have h3 := h1.high
      have h4 := h0.pos
      have h5 := h0.small
      have h6 := h.pos
      rw [hD] at h2 h3
      simp only [Int.cast_zero, zero_mul, add_zero] at h2 h3
      rcases he0 with g0 | g0 <;> rcases he1 with g1 | g1 <;> rcases hδ with g | g <;>
        rw [g] at h2 h3 <;> simp only [g0, g1] at h2 h3 h4 h5 <;> linarith
    rcases hne with hs | hs | hs
    · subst s1
      have hyy : y t0 = y t1 := by
        rw [← hst1, up_zero]
        exact h0.meet.symm
      obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.ly (m := 0) h00 ht0 ht1 (Or.inr ht01.ne) (by simp [deck, hyy])
      have hgap := self_gap h.pos h.ly (m := 0) h00 ht0 ht1 (Or.inr ht01.ne) (by simp [deck, hyy]) htc.arr
      rw [up_zero] at htc
      obtain ⟨ea, Da, -, hme0⟩ := meet_any h h0 h1 h00 hs0 hmem0 hst0
      obtain ⟨g2, g3⟩ := arr_unique (sec_up 0 (h.lx.sec s0 hs0)) (h.ly.sec t0 ht0) hst0 hme0.arr harr0
      rw [g2, g3] at hme0
      obtain ⟨eb, Db, -, hme1⟩ := meet_any h h0 h1 h00 hs0 hmem1 hst1
      obtain ⟨g4, g5⟩ := arr_unique (sec_up 0 (h.lx.sec s0 hs0)) (h.ly.sec t1 ht1) hst1 hme1.arr h1.arr
      rw [g4, g5] at hme1
      have h3 := three (h.ly.sec t0 ht0) (sec_up 0 (h.lx.sec s0 hs0)) (h.ly.sec t1 ht1) hme0.symm hme1 htc.toMeet
        (Or.inr (Or.inr htc))
      have hD : (D : ℝ) = (D1 : ℝ) - D0 := by
        have := h3.1
        rw [this]
        push_cast
        ring
      rw [hD] at hgap
      simp only [Int.cast_zero, zero_mul, zero_add] at hgap
      have h2 := h1.low
      have h3' := h1.high
      have h4 := h0.pos
      have h5 := h0.small
      have h6 := h.pos
      simp only [Int.cast_zero, zero_mul, add_zero] at h2 h3'
      have hse : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
      rcases he0 with g0 | g0 <;> rcases he1 with g1 | g1 <;> rcases hse with g | g <;>
        simp only [g, g0, g1] at hgap h2 h3' h4 h5 <;> linarith
    · obtain ⟨Ah, gA1, gA2⟩ := hxx s1 s0 hs has0.le hs1T.le
      have k10 := E1hi s1 hs1m hs Ah v10 gA1 r10
      have k01 := E3lo s0 hs0m hs Ah v01 gA2 r01
      refine hfin ((e1.sign - e0.sign) / 2) ?_ (Or.inl rfl)
      have : fullTurn * ((D1 : ℝ) - D0) = fullTurn * ((e1.sign - e0.sign) / 2) := by
        unfold fullTurn at h10 h01 ⊢
        linear_combination k01 - k10 + h10 - h01
      have h2pi : fullTurn ≠ 0 := by unfold fullTurn; positivity
      linear_combination mul_left_cancel₀ h2pi this
    · obtain ⟨Ah, gA1, gA2⟩ := hxx s0 s1 hs has1.le hs0T.le
      have k01 := E3hi s0 hs0m hs Ah v01 gA1 r01
      have k10 := E1lo s1 hs1m hs Ah v10 gA2 r10
      refine hfin (-e0.sign) ?_ (Or.inr rfl)
      have : fullTurn * ((D1 : ℝ) - D0) = fullTurn * (-e0.sign) := by
        unfold fullTurn at h10 h01 ⊢
        linear_combination k01 - k10 + h10 - h01
      have h2pi : fullTurn ≠ 0 := by unfold fullTurn; positivity
      linear_combination mul_left_cancel₀ h2pi this
  · have hβ : 0 ≤ β := h1.adm.resolve_left hm
    -- the lift of `up m x - x`
    obtain ⟨G, hG, hGd, hGr, hGc⟩ := deck_lift h.pos h.lx h1.adm hm ha hTfar
    have gval : ∀ u ∈ Icc a T, ∀ v ∈ Icc a T, ∃ w,
        Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => G u' v) (sg (up m x) x Sx Sx u v) (x v) u w ∧
        Val x Sx (Tf false v) (Icc a T) (fun v' => G u v') (-sg (up m x) x Sx Sx u v) (up m x u) v w := by
      intro u hu v hv
      have hu0 : 0 < u := ha.trans_le hu.1
      have hv0 : 0 < v := ha.trans_le hv.1
      refine val_ex haT haT hu hv (sec_up m (h.lx.sec u hu0)) (h.lx.sec v hv0) hG (fun he => ?_)
      obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.lx h1.adm hu0 hv0 (Or.inl hm) he
      exact ⟨e, D, sg_eq (sec_up m (h.lx.sec u hu0)) (h.lx.sec v hv0) he htc.arr,
        pot_xx hTf h1.adm hu0 hv0 (Or.inl hm) he htc.arr, Or.inr htc⟩
    have hmsg : (m.sign : ℝ) = 1 ∨ (m.sign : ℝ) = -1 := by
      rcases lt_or_gt_of_ne hm with h2 | h2
      · exact Or.inr (by rw [Int.sign_eq_neg_one_of_neg h2]; norm_num)
      · exact Or.inl (by rw [Int.sign_eq_one_of_pos h2]; norm_num)
    obtain ⟨κ5, hκ5⟩ : ∃ κ : ℝ, κ = if d then 0 else (1 - (m.sign : ℝ)) * π := ⟨_, rfl⟩
    obtain ⟨κ6, hκ6⟩ : ∃ κ : ℝ, κ = if d then -(m.sign : ℝ) * π else π := ⟨_, rfl⟩
    have hκ5int : ∃ j : ℤ, κ5 = j * π := by
      cases d
      · exact ⟨1 - m.sign, by rw [hκ5]; push_cast; simp⟩
      · exact ⟨0, by rw [hκ5]; simp⟩
    have hκ6int : ∃ j : ℤ, κ6 = j * π := by
      cases d
      · exact ⟨1, by rw [hκ6]; simp⟩
      · exact ⟨-m.sign, by rw [hκ6]; push_cast; simp⟩
    have hIo : (Icc a T).OrdConnected := ordConnected_Icc
    have hInt : (Icc a T).Nontrivial :=
      ⟨a, left_mem_Icc.mpr haT.le, T, right_mem_Icc.mpr haT.le, haT.ne⟩
    have hTm : T ∈ Icc a T := right_mem_Icc.mpr haT.le
    have hupc : Continuous (up m x) := by
      have := h.lx.cont
      unfold up deck
      fun_prop
    have hys0 : y t0 = x s0 := h0.meet.symm
    have hyt1 : y t1 = up m x s1 := hst1.symm
    have hupre : ∀ s, (up m x s).re = (x s).re := fun s => deck_re m (x s)
    -- the row of `s0` against the lift of `up m x - x`
    have E5 : ∀ u ∈ Icc a T, ∀ v w,
        Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => Fm u' t0) (sg (up m x) y Sx Sy u t0) (y t0) u v →
        Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => G u' s0) (sg (up m x) x Sx Sx u s0) (x s0) u w →
        v = w + κ5 := by
      have hsig : ∀ u ∈ Icc a T, up m x u = x s0 → sg (up m x) x Sx Sx u s0 = sg (up m x) y Sx Sy u t0 := by
        intro u hu he
        have hu0 : 0 < u := ha.trans_le hu.1
        have hut : up m x u = y t0 := he.trans h0.meet
        obtain ⟨e', D', -, hme⟩ := meet_any h h0 h1 h1.adm hu0 hmem0 hut
        obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.lx h1.adm hu0 hs0 (Or.inl hm) he
        have h2 : e = e' :=
          between0 h h0 h1 (k := (false, m)) h1.adm hu0 (by simp) (Or.inl (fun hh => hm (Prod.mk.inj hh).2))
            (by rw [cv_x]; exact hut) (by rw [cv_x, sl_x]; exact htc.arr) (by rw [cv_x, sl_x]; exact hme.arr)
        rw [sg_eq (sec_up m (h.lx.sec u hu0)) (h.lx.sec s0 hs0) he htc.arr,
          sg_eq (sec_up m (h.lx.sec u hu0)) (h.ly.sec t0 ht0) hut hme.arr, h2]
      have hVG : ∀ u ∈ Icc a T, ∃ w,
          Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => G u' s0) (sg (up m x) x Sx Sx u s0) (x s0) u w :=
        fun u hu => by
          obtain ⟨w, g, -⟩ := gval u hu s0 hs0m
          exact ⟨w, g⟩
      have hVG' : ∀ u ∈ Icc a T, ∀ w,
          Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => G u' s0) (sg (up m x) x Sx Sx u s0) (x s0) u w →
          Val (up m x) Sx (Tf false u) (Icc a T) (fun u' => G u' s0 + κ5) (sg (up m x) y Sx Sy u t0) (y t0) u
            (w + κ5) := fun u hu w g => by
        have g' := val_sig (σ' := sg (up m x) y Sx Sy u t0) (val_add κ5 g) (hsig u hu)
        rwa [hys0]
      have hFc : ContinuousOn (fun u => Fm u t0) {u | u ∈ Icc a T ∧ up m x u ≠ y t0} :=
        hFm.1.comp (f := fun u : ℝ => (u, t0)) (by fun_prop) fun u hu => ⟨⟨hu.1, hmem0⟩, hu.2⟩
      have hGc' : ContinuousOn (fun u => G u s0 + κ5) {u | u ∈ Icc a T ∧ up m x u ≠ y t0} := by
        refine (hG.1.comp (f := fun u : ℝ => (u, s0)) (by fun_prop) fun u hu => ?_).add continuousOn_const
        exact ⟨⟨hu.1, hs0m⟩, fun hh => hu.2 (hh.trans h0.meet)⟩
      obtain ⟨K, hK⟩ := row_same (I := Icc a T) hIo hInt (c := up m x) (S := Sx) (p := y t0) (T := Tf false)
        (σ := fun u => sg (up m x) y Sx Sy u t0) (ℓ := fun u => Fm u t0) (ℓ' := fun u => G u s0 + κ5)
        hupc.continuousOn hFc hGc'
        (fun u hu hne => by
          obtain ⟨j, hj⟩ := hκ5int
          have hne' : up m x u ≠ x s0 := fun hh => hne (hh.trans h0.meet)
          have g1 := hFm.2 u t0 ⟨hu, hmem0⟩ hne
          have g2 := hG.2 u s0 ⟨hu, hs0m⟩ hne'
          obtain ⟨n, hn⟩ := argOf_sub g1 g2 (Or.inl (by rw [hys0]))
          exact ⟨n - j, by push_cast; linear_combination hn - hj⟩)
        (fun u hu _ => by
          obtain ⟨v, g, -⟩ := lval h h0 h1 hTf h1.adm ha haT hFm hu hmem0
          obtain ⟨w, gw⟩ := hVG u hu
          exact ⟨⟨v, g⟩, ⟨_, hVG' u hu w gw⟩⟩)
      have hK0 : K = 0 := by
        have hne : up m x T ≠ y t0 := fun hh => hfarne s0 ⟨has0.le, hs0T⟩ (by
          rw [← hupre T, hh, hys0])
        have := hK T hTm _ _ (Or.inl ⟨hne, rfl⟩) (Or.inl ⟨hne, rfl⟩)
        dsimp only at this
        rw [hFmT t0 hmem0, hGr s0 ⟨has0.le, hs0T⟩, hys0, hκ5] at this
        cases d
        · simp only [Bool.false_eq_true, ite_false] at this
          linarith
        · simp only [ite_true] at this
          linarith
      intro u hu v w g1 g2
      have := hK u hu v _ g1 (hVG' u hu w g2)
      linarith
    -- the row of `t1` against the lift of `up m x - x`
    have E6 : ∀ v ∈ Icc a T, ∀ a' b,
        Val x Sx (Tf false v) (Icc a T) (fun u' => F0 u' t1) (sg x y Sx Sy v t1) (y t1) v a' →
        Val x Sx (Tf false v) (Icc a T) (fun v' => G s1 v') (-sg (up m x) x Sx Sx s1 v) (up m x s1) v b →
        a' = b + κ6 := by
      have hsig : ∀ v ∈ Icc a T, x v = up m x s1 → -sg (up m x) x Sx Sx s1 v = sg x y Sx Sy v t1 := by
        intro v hv he
        have hv0 : 0 < v := ha.trans_le hv.1
        have hvt : up 0 x v = y t1 := by rw [up_zero]; exact he.trans hst1
        obtain ⟨e', D', -, hme⟩ := meet_any h h0 h1 h00 hv0 hmem1 hvt
        obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.lx h1.adm hs1 hv0 (Or.inl hm) he.symm
        have h2 : e.opp = e' := by
          refine between1 h h0 h1 (k := (false, 0)) h00 hv0 (by simp) (Or.inl (fun hh => hm (Prod.mk.inj hh).2.symm))
            (by rw [cv_x]; exact hvt) (D := -D) (D' := D') ?_ ?_
          · rw [cv_x, up_zero, sl_x]
            exact htc.back
          · rw [cv_x, sl_x]
            exact hme.arr
        have h3 := sg_eq (sec_up 0 (h.lx.sec v hv0)) (h.ly.sec t1 ht1) hvt hme.arr
        rw [up_zero] at h3
        rw [sg_eq (sec_up m (h.lx.sec s1 hs1)) (h.lx.sec v hv0) he.symm htc.arr, h3, ← h2, opp_sign]
      have hVG : ∀ v ∈ Icc a T, ∃ w,
          Val x Sx (Tf false v) (Icc a T) (fun v' => G s1 v') (-sg (up m x) x Sx Sx s1 v) (up m x s1) v w :=
        fun v hv => by
          obtain ⟨w, -, g⟩ := gval s1 hs1m v hv
          exact ⟨w, g⟩
      have hVG' : ∀ v ∈ Icc a T, ∀ w,
          Val x Sx (Tf false v) (Icc a T) (fun v' => G s1 v') (-sg (up m x) x Sx Sx s1 v) (up m x s1) v w →
          Val x Sx (Tf false v) (Icc a T) (fun v' => G s1 v' + κ6) (sg x y Sx Sy v t1) (y t1) v (w + κ6) :=
        fun v hv w g => by
          have g' := val_sig (σ' := sg x y Sx Sy v t1) (val_add κ6 g) (hsig v hv)
          rwa [hyt1]
      have hL : ∀ v ∈ Icc a T, ∃ w,
          Val x Sx (Tf false v) (Icc a T) (fun u' => F0 u' t1) (sg x y Sx Sy v t1) (y t1) v w := fun v hv => by
        obtain ⟨w, g, -⟩ := lval h h0 h1 hTf h00 ha haT hF0 hv hmem1
        rw [up_zero] at g
        exact ⟨w, g⟩
      have hFc : ContinuousOn (fun u => F0 u t1) {u | u ∈ Icc a T ∧ x u ≠ y t1} :=
        hF0.1.comp (f := fun u : ℝ => (u, t1)) (by fun_prop) fun u hu =>
          ⟨⟨hu.1, hmem1⟩, by rw [up_zero]; exact hu.2⟩
      have hGc' : ContinuousOn (fun u => G s1 u + κ6) {u | u ∈ Icc a T ∧ x u ≠ y t1} := by
        refine (hG.1.comp (f := fun u : ℝ => (s1, u)) (by fun_prop) fun u hu => ?_).add continuousOn_const
        exact ⟨⟨hs1m, hu.1⟩, fun hh => hu.2 (hh.symm.trans hst1)⟩
      obtain ⟨K, hK⟩ := row_same (I := Icc a T) hIo hInt (c := x) (S := Sx) (p := y t1) (T := Tf false)
        (σ := fun v => sg x y Sx Sy v t1) (ℓ := fun u => F0 u t1) (ℓ' := fun u => G s1 u + κ6)
        h.lx.cont.continuousOn hFc hGc'
        (fun v hv hne => by
          obtain ⟨j, hj⟩ := hκ6int
          have hne0' : up 0 x v ≠ y t1 := by rw [up_zero]; exact hne
          have hne' : up m x s1 ≠ x v := fun hh => hne (hh.symm.trans hst1)
          have g1 := hF0.2 v t1 ⟨hv, hmem1⟩ hne0'
          rw [up_zero] at g1
          have g2 := hG.2 s1 v ⟨hs1m, hv⟩ hne'
          obtain ⟨n, hn⟩ := argOf_sub g1 g2 (Or.inr (by rw [hyt1]; ring))
          exact ⟨n - j, by push_cast; linear_combination hn - hj⟩)
        (fun v hv _ => by
          obtain ⟨w, gw⟩ := hVG v hv
          exact ⟨hL v hv, ⟨_, hVG' v hv w gw⟩⟩)
      have hK0 : K = 0 := by
        have hne : x T ≠ y t1 := fun hh => hfarne s1 ⟨has1.le, hs1T⟩ (by
          rw [hh, hyt1, hupre])
        have := hK T hTm _ _ (Or.inl ⟨hne, rfl⟩) (Or.inl ⟨hne, rfl⟩)
        dsimp only at this
        have hF0T1 := hF0T t1 hmem1
        rw [up_zero] at hF0T1
        rw [hF0T1, hGc s1 ⟨has1.le, hs1T⟩, hyt1] at this
        have hz : x T - up m x s1 = -(up m x s1 - x T) := by ring
        have hre : (up m x s1 - x T).re = (x s1).re - (x T).re := by rw [Complex.sub_re, hupre]
        have h2 := hTfar.2 s1 ⟨has1.le, hs1T⟩
        rw [hz] at this
        rw [hκ6] at this
        cases d
        · simp only [Bool.false_eq_true, ite_false] at this h2
          rw [nrm_neg_pos (by rw [hre]; linarith)] at this
          linarith
        · simp only [ite_true] at this h2
          rw [nrm_neg_neg (by rw [hre]; linarith)] at this
          linarith
      intro v hv a' b g1 g2
      have := hK v hv a' _ g1 (hVG' v hv b g2)
      linarith
    -- the two far corners
    obtain ⟨gg, gG1, gG2⟩ := gval s1 hs1m s0 hs0m
    have k5 := E5 s1 hs1m v10 gg r10 gG1
    rw [up_zero] at r01
    have k6 := E6 s0 hs0m v01 gg r01 gG2
    have hrel : κ6 - κ5 = e0.sign * π - fullTurn * D0 + fullTurn * D1 := by
      linear_combination h01 - h10 + k5 - k6
    have hδ : (d = true ∧ (D1 : ℝ) - D0 = (-(m.sign : ℝ) - e0.sign) / 2) ∨
        (d = false ∧ (D1 : ℝ) - D0 = ((m.sign : ℝ) - e0.sign) / 2) := by
      have h2pi : (2 * π) ≠ 0 := by positivity
      rw [hκ5, hκ6] at hrel
      unfold fullTurn at hrel
      cases d
      · refine Or.inr ⟨rfl, mul_left_cancel₀ h2pi ?_⟩
        simp only [Bool.false_eq_true, ite_false] at hrel
        linear_combination -hrel
      · refine Or.inl ⟨rfl, mul_left_cancel₀ h2pi ?_⟩
        simp only [ite_true] at hrel
        linear_combination -hrel
    have hmcase : (m : ℝ) = (m.sign : ℝ) ∨ 2 * P ≤ (m.sign : ℝ) * ((m : ℝ) * (P + β)) := by
      have hP := h.pos
      rcases lt_or_gt_of_ne hm with h2 | h2
      · rw [Int.sign_eq_neg_one_of_neg h2]
        rcases (show m = -1 ∨ m ≤ -2 by omega) with h3 | h3
        · exact Or.inl (by rw [h3])
        · have h4 : (m : ℝ) ≤ -2 := by exact_mod_cast h3
          refine Or.inr ?_
          push_cast
          nlinarith
      · rw [Int.sign_eq_one_of_pos h2]
        rcases (show m = 1 ∨ 2 ≤ m by omega) with h3 | h3
        · exact Or.inl (by rw [h3])
        · have h4 : (2 : ℝ) ≤ m := by exact_mod_cast h3
          refine Or.inr ?_
          push_cast
          nlinarith
    obtain ⟨hdT, hme0, hD10, hβP⟩ := numbers (d := d) (δ := (D1 : ℝ) - D0) h.pos hβ he0 hmsg h0.pos h0.small
      hd1abs hmcase (by ring) hδ
    have hms : (m.sign : ℝ) = e0.sign := by
      rcases he0 with g | g
      · have : m = 1 := by exact_mod_cast hme0.trans g
        rw [g, this]
        norm_num
      · have : m = -1 := by
          have h2 : (m : ℝ) = ((-1 : ℤ) : ℝ) := by rw [hme0, g]; norm_num
          exact_mod_cast h2
        rw [g, this]
        norm_num
    by_cases hs : s1 = s0
    · subst s1
      have hdk : deck m (y t0) = y t1 := by
        rw [← hst1, hys0]
        rfl
      obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.ly h1.adm ht0 ht1 (Or.inl hm) hdk
      have hgap := self_gap h.pos h.ly h1.adm ht0 ht1 (Or.inl hm) hdk htc.arr
      obtain ⟨ea, Da, -, hmea⟩ := meet_any h h0 h1 h00 hs0 hmem0 hst0
      obtain ⟨g2, g3⟩ := arr_unique (sec_up 0 (h.lx.sec s0 hs0)) (h.ly.sec t0 ht0) hst0 hmea.arr harr0
      rw [g2, g3] at hmea
      have hab : Meet (up m y) (up m x) Sy Sx t0 s0 e0.opp (-D0) := by
        have hhere : up m y t0 = up m x s0 := by
          unfold up
          rw [hys0]
        have hback := hmea.back
        rw [up_zero] at hback
        have hA := arr_up m hback
        have hnb := arr_nb hhere hA
        have hadm : Adm β (((true, m) : Bool × ℤ).2 - ((false, m) : Bool × ℤ).2) := Or.inl (sub_self m)
        have hO := obeys_all h (true, m) (false, m) hadm
        have hl := low_of h (i := (true, m)) (j := (false, m)) hadm ht0 hs0 hhere hnb
        exact meet_of h.pos ht0 hs0 (sec_up m (h.ly.sec t0 ht0)) (sec_up m (h.lx.sec s0 hs0)) hO hhere hnb hl hA
      obtain ⟨eb, Db, -, hmeb⟩ := meet_any h h0 h1 h1.adm hs0 hmem1 hst1
      obtain ⟨g4, g5⟩ := arr_unique (sec_up m (h.lx.sec s0 hs0)) (h.ly.sec t1 ht1) hst1 hmeb.arr h1.arr
      rw [g4, g5] at hmeb
      have h3 := three (sec_up m (h.ly.sec t0 ht0)) (sec_up m (h.lx.sec s0 hs0)) (h.ly.sec t1 ht1) hab hmeb
        htc.toMeet (Or.inr (Or.inr htc))
      have hD : (D : ℝ) = (D1 : ℝ) - D0 := by
        rw [h3.1]
        push_cast
        ring
      rw [hD, hD10, hme0] at hgap
      have hP := h.pos
      have hse : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
      rcases he0 with g | g <;> rcases hse with g' | g' <;> rw [g, g'] at hgap <;> linarith
    · -- the lift of `up m y - y`
      obtain ⟨T', d', hT', hTfar', -, -⟩ := far_of h.ly.cont h.ly.esc t0 0 t1
      obtain ⟨H, hH, hHd, -, -⟩ := deck_lift h.pos h.ly h1.adm hm ht0 hTfar'
      have hsub : Icc t0 t1 ⊆ Icc t0 T' := Icc_subset_Icc_right hT'.le
      have hH' : LiftOn (Icc t0 t1 ×ˢ Icc t0 t1) (up m y) y H :=
        ⟨hH.1.mono fun p hp => ⟨⟨hsub hp.1.1, hsub hp.1.2⟩, hp.2⟩,
          fun s t hst hne => hH.2 s t ⟨hsub hst.1, hsub hst.2⟩ hne⟩
      have hval : ∀ u ∈ Icc t0 t1, ∀ v ∈ Icc t0 t1, ∃ w,
          Val (up m y) Sy (Tf true u) (Icc t0 t1) (fun u' => H u' v) (sg (up m y) y Sy Sy u v) (y v) u w ∧
          Val y Sy (Tf true v) (Icc t0 t1) (fun v' => H u v') (-sg (up m y) y Sy Sy u v) (up m y u) v w := by
        intro u hu v hv
        have hu0 : 0 < u := ht0.trans_le hu.1
        have hv0 : 0 < v := ht0.trans_le hv.1
        refine val_ex ht01 ht01 hu hv (sec_up m (h.ly.sec u hu0)) (h.ly.sec v hv0) hH' (fun he => ?_)
        obtain ⟨e, D, htc, -⟩ := self_touch h.pos h.ly h1.adm hu0 hv0 (Or.inl hm) he
        exact ⟨e, D, sg_eq (sec_up m (h.ly.sec u hu0)) (h.ly.sec v hv0) he htc.arr,
          pot_yy hTf h1.adm hu0 hv0 hu hv (Or.inl hm) he htc.arr, Or.inr htc⟩
      have hIo' : (Icc t0 t1).OrdConnected := ordConnected_Icc
      have hInt' : (Icc t0 t1).Nontrivial := ⟨t0, hmem0, t1, hmem1, ht01.ne⟩
      have hxy : up m x s0 = up m y t0 := by
        unfold up
        rw [hys0]
      have hxy1 : y t1 = deck m (x s1) := hyt1
      have hmneg : Adm β (-m) := Or.inr hβ
      have hdT0 : κ5 = 0 := by rw [hκ5, hdT]; simp
      have hκ60 : κ6 = -(m.sign : ℝ) * π := by rw [hκ6, hdT]; simp
      -- the value of `H` on its diagonal
      have hdiag : ∀ u ∈ Icc t0 t1, H u u = (m.sign : ℝ) * (π / 2) := fun u hu => hHd u (hsub hu)
      -- the column of `s0` is the row of `t0`
      have I1 : ∀ t ∈ Icc t0 t1, ∀ v w,
          Val y Sy (Tf true t) (Icc t0 t1) (fun u => Fm s0 u) (-sg (up m x) y Sx Sy s0 t) (up m x s0) t v →
          Val y Sy (Tf true t) (Icc t0 t1) (fun u => H t0 u) (-sg (up m y) y Sy Sy t0 t) (up m y t0) t w →
          v = w := by
        have hsig : ∀ t ∈ Icc t0 t1, y t = up m x s0 →
            -sg (up m y) y Sy Sy t0 t = -sg (up m x) y Sx Sy s0 t := by
          intro t ht he
          have ht' : 0 < t := ht0.trans_le ht.1
          have htne : t ≠ t0 := by
            rintro rfl
            exact deck_ne hm (y t) ((he.trans hxy).symm)
          have htt : t0 < t := lt_of_le_of_ne ht.1 htne.symm
          have hxt : up m x s0 = y t := he.symm
          have hdk : deck m (y t0) = y t := by rw [he, hxy]; rfl
          obtain ⟨e, D, -, hme⟩ := meet_any h h0 h1 h1.adm hs0 ht hxt
          obtain ⟨e', D', htc, -⟩ := self_touch h.pos h.ly h1.adm ht0 ht' (Or.inl hm) hdk
          have g1 := arr_up (-m) hme.back
          rw [up_up, add_neg_cancel, up_zero] at g1
          have g2 := arr_up (-m) htc.back
          rw [up_up, add_neg_cancel, up_zero] at g2
          have hc : up (-m) y t = y t0 := by
            unfold up
            rw [← hdk]
            unfold deck
            push_cast
            ring
          have h2 : e.opp = e'.opp :=
            between0 h h0 h1 (k := (true, -m)) hmneg ht' (fun _ => ⟨htt, ht.2⟩) (Or.inl (by simp))
              (by rw [cv_y]; exact hc) (by rw [cv_y, sl_y]; exact g1) (by rw [cv_y, sl_y]; exact g2)
          have h3 : e = e' := by
            cases e <;> cases e' <;> simp [Side.opp] at h2 ⊢
          rw [sg_eq (sec_up m (h.ly.sec t0 ht0)) (h.ly.sec t ht') hdk htc.arr,
            sg_eq (sec_up m (h.lx.sec s0 hs0)) (h.ly.sec t ht') hxt hme.arr, h3]
        have hVH : ∀ t ∈ Icc t0 t1, ∃ w,
            Val y Sy (Tf true t) (Icc t0 t1) (fun u => H t0 u) (-sg (up m y) y Sy Sy t0 t) (up m y t0) t w :=
          fun t ht => by
            obtain ⟨w, -, g⟩ := hval t0 hmem0 t ht
            exact ⟨w, g⟩
        have hVH' : ∀ t ∈ Icc t0 t1, ∀ w,
            Val y Sy (Tf true t) (Icc t0 t1) (fun u => H t0 u) (-sg (up m y) y Sy Sy t0 t) (up m y t0) t w →
            Val y Sy (Tf true t) (Icc t0 t1) (fun u => H t0 u) (-sg (up m x) y Sx Sy s0 t) (up m x s0) t w :=
          fun t ht w g => by
            rw [hxy]
            exact val_sig g (fun he => hsig t ht (he.trans hxy.symm))
        have hFc : ContinuousOn (fun u => Fm s0 u) {u | u ∈ Icc t0 t1 ∧ y u ≠ up m x s0} :=
          hFm.1.comp (f := fun u : ℝ => (s0, u)) (by fun_prop) fun u hu => ⟨⟨hs0m, hu.1⟩, hu.2.symm⟩
        have hHc : ContinuousOn (fun u => H t0 u) {u | u ∈ Icc t0 t1 ∧ y u ≠ up m x s0} :=
          hH'.1.comp (f := fun u : ℝ => (t0, u)) (by fun_prop) fun u hu =>
            ⟨⟨hmem0, hu.1⟩, fun hh => hu.2 (hh.symm.trans hxy.symm)⟩
        obtain ⟨K, hK⟩ := row_same (I := Icc t0 t1) hIo' hInt' (c := y) (S := Sy) (p := up m x s0) (T := Tf true)
          (σ := fun t => -sg (up m x) y Sx Sy s0 t) (ℓ := fun u => Fm s0 u) (ℓ' := fun u => H t0 u)
          h.ly.cont.continuousOn hFc hHc
          (fun t ht hne => by
            have g1 := hFm.2 s0 t ⟨hs0m, ht⟩ hne.symm
            have g2 := hH'.2 t0 t ⟨hmem0, ht⟩ (fun hh => hne (hh.symm.trans hxy.symm))
            exact argOf_sub g1 g2 (Or.inl (by rw [hxy])))
          (fun t ht _ => by
            obtain ⟨v, -, g⟩ := lval h h0 h1 hTf h1.adm ha haT hFm hs0m ht
            obtain ⟨w, gw⟩ := hVH t ht
            exact ⟨⟨v, g⟩, ⟨w, hVH' t ht w gw⟩⟩)
        have hK0 : K = 0 := by
          obtain ⟨v, r, g⟩ := lval h h0 h1 hTf h1.adm ha haT hFm hs0m hmem0
          obtain ⟨w, gw⟩ := hVH t0 hmem0
          have h2 := hK t0 hmem0 v w g (hVH' t0 hmem0 w gw)
          have hne1 : y t0 ≠ up m x s0 := fun hh => deck_ne hm (x s0) (hh.symm.trans hys0)
          have hne2 : y t0 ≠ up m y t0 := fun hh => deck_ne hm (y t0) hh.symm
          have hv : v = Fm s0 t0 := by exact (val_ne g hne1 :)
          have hw' : w = H t0 t0 := by exact (val_ne gw hne2 :)
          obtain ⟨z, gz, -⟩ := gval s0 hs0m s0 hs0m
          have hz : z = G s0 s0 := by exact (val_ne gz (deck_ne hm (x s0)) :)
          have h3 := E5 s0 hs0m v z r gz
          rw [← h2, hw', hdiag t0 hmem0]
          rw [hz, hGd s0 hs0m, hdT0] at h3
          linarith
        intro t ht v w g1 g2
        have := hK t ht v w g1 (hVH' t ht w g2)
        linarith
      -- the column of `s1` is the column of `t1`, turned by a half turn
      have I2 : ∀ t ∈ Icc t0 t1, ∀ v w,
          Val y Sy (Tf true t) (Icc t0 t1) (fun u => F0 s1 u) (-sg x y Sx Sy s1 t) (x s1) t v →
          Val (up m y) Sy (Tf true t) (Icc t0 t1) (fun u => H u t1) (sg (up m y) y Sy Sy t t1) (y t1) t w →
          v = w - (m.sign : ℝ) * π := by
        have hsig : ∀ t ∈ Icc t0 t1, y t = x s1 → sg (up m y) y Sy Sy t t1 = -sg x y Sx Sy s1 t := by
          intro t ht he
          have ht' : 0 < t := ht0.trans_le ht.1
          have htne : t ≠ t1 := by
            rintro rfl
            exact deck_ne hm (x s1) (hxy1.symm.trans he)
          have htt : t < t1 := lt_of_le_of_ne ht.2 htne
          have hxt : up 0 x s1 = y t := by rw [up_zero]; exact he.symm
          have hdk : deck m (y t) = y t1 := by rw [he, hxy1]
          obtain ⟨e, D, -, hme⟩ := meet_any h h0 h1 h00 hs1 ht hxt
          obtain ⟨e', D', htc, -⟩ := self_touch h.pos h.ly h1.adm ht' ht1 (Or.inl hm) hdk
          have g1 := arr_up m hme.back
          rw [up_up, zero_add] at g1
          have h2 : e.opp = e' :=
            between1 h h0 h1 (k := (true, m)) h1.adm ht' (fun _ => ⟨ht.1, htt⟩)
              (Or.inl (by simp)) (by rw [cv_y]; exact hdk) (by rw [cv_y, sl_y]; exact g1)
              (by rw [cv_y, sl_y]; exact htc.arr)
          have h3 := sg_eq (sec_up 0 (h.lx.sec s1 hs1)) (h.ly.sec t ht') hxt hme.arr
          rw [up_zero] at h3
          rw [sg_eq (sec_up m (h.ly.sec t ht')) (h.ly.sec t1 ht1) hdk htc.arr, h3, ← h2, opp_sign]
        have hVH : ∀ t ∈ Icc t0 t1, ∃ w,
            Val (up m y) Sy (Tf true t) (Icc t0 t1) (fun u => H u t1) (sg (up m y) y Sy Sy t t1) (y t1) t w :=
          fun t ht => by
            obtain ⟨w, g, -⟩ := hval t ht t1 hmem1
            exact ⟨w, g⟩
        have hVH' : ∀ t ∈ Icc t0 t1, ∀ w,
            Val (up m y) Sy (Tf true t) (Icc t0 t1) (fun u => H u t1) (sg (up m y) y Sy Sy t t1) (y t1) t w →
            Val y Sy (Tf true t) (Icc t0 t1) (fun u => H u t1 + -(m.sign : ℝ) * π) (-sg x y Sx Sy s1 t) (x s1) t
              (w + -(m.sign : ℝ) * π) :=
          fun t ht w g => by
            rw [hxy1] at g
            exact val_sig (val_add (-(m.sign : ℝ) * π) ((val_up m).mp g)) (hsig t ht)
        have hL : ∀ t ∈ Icc t0 t1, ∃ v,
            Val y Sy (Tf true t) (Icc t0 t1) (fun u => F0 s1 u) (-sg x y Sx Sy s1 t) (x s1) t v := fun t ht => by
          obtain ⟨v, -, g⟩ := lval h h0 h1 hTf h00 ha haT hF0 hs1m ht
          rw [up_zero] at g
          exact ⟨v, g⟩
        have hFc : ContinuousOn (fun u => F0 s1 u) {u | u ∈ Icc t0 t1 ∧ y u ≠ x s1} :=
          hF0.1.comp (f := fun u : ℝ => (s1, u)) (by fun_prop) fun u hu =>
            ⟨⟨hs1m, hu.1⟩, by rw [up_zero]; exact hu.2.symm⟩
        have hne3 : ∀ u, y u ≠ x s1 → up m y u ≠ y t1 := fun u hu hh =>
          hu ((deck_inj m).mp (hh.trans hxy1))
        have hHc : ContinuousOn (fun u => H u t1 + -(m.sign : ℝ) * π) {u | u ∈ Icc t0 t1 ∧ y u ≠ x s1} :=
          (hH'.1.comp (f := fun u : ℝ => (u, t1)) (by fun_prop) fun u hu =>
            ⟨⟨hu.1, hmem1⟩, hne3 u hu.2⟩).add continuousOn_const
        obtain ⟨K, hK⟩ := row_same (I := Icc t0 t1) hIo' hInt' (c := y) (S := Sy) (p := x s1) (T := Tf true)
          (σ := fun t => -sg x y Sx Sy s1 t) (ℓ := fun u => F0 s1 u)
          (ℓ' := fun u => H u t1 + -(m.sign : ℝ) * π)
          h.ly.cont.continuousOn hFc hHc
          (fun t ht hne => by
            have hne0' : up 0 x s1 ≠ y t := by rw [up_zero]; exact hne.symm
            have g1 := hF0.2 s1 t ⟨hs1m, ht⟩ hne0'
            rw [up_zero] at g1
            have g2 := hH'.2 t t1 ⟨ht, hmem1⟩ (hne3 t hne)
            have hz : up m y t - y t1 = -(x s1 - y t) := by
              rw [hxy1]
              unfold up deck
              ring
            obtain ⟨n, hn⟩ := argOf_sub g1 g2 (Or.inr hz)
            have h4 : ∃ j : ℤ, -(m.sign : ℝ) * π = j * π := ⟨-m.sign, by push_cast; ring⟩
            obtain ⟨j, hj⟩ := h4
            exact ⟨n - j, by push_cast; linear_combination hn - hj⟩)
          (fun t ht _ => by
            obtain ⟨w, gw⟩ := hVH t ht
            exact ⟨hL t ht, ⟨_, hVH' t ht w gw⟩⟩)
        have hK0 : K = 0 := by
          obtain ⟨v, r, g⟩ := lval h h0 h1 hTf h00 ha haT hF0 hs1m hmem1
          rw [up_zero] at r g
          obtain ⟨w, gw⟩ := hVH t1 hmem1
          have h2 := hK t1 hmem1 v _ g (hVH' t1 hmem1 w gw)
          have hne1 : y t1 ≠ x s1 := fun hh => deck_ne hm (x s1) (hxy1.symm.trans hh)
          have hne2 : up m y t1 ≠ y t1 := deck_ne hm (y t1)
          have hw' : w = H t1 t1 := by exact (val_ne gw hne2 :)
          obtain ⟨z, -, gz⟩ := gval s1 hs1m s1 hs1m
          have hz : z = G s1 s1 := by exact (val_ne gz (deck_ne hm (x s1)).symm :)
          have h3 := E6 s1 hs1m v z r gz
          rw [← h2, hw', hdiag t1 hmem1]
          rw [hz, hGd s1 hs1m, hκ60] at h3
          linarith
        intro t ht v w g1 g2
        have := hK t ht v _ g1 (hVH' t ht w g2)
        linarith
      -- the corner `(t0, t1)` of `H`
      obtain ⟨Hh, gH1, gH2⟩ := hval t0 hmem0 t1 hmem1
      obtain ⟨vm, rm, cm⟩ := lval h h0 h1 hTf h1.adm ha haT hFm hs0m hmem1
      obtain ⟨vz, rz, cz⟩ := lval h h0 h1 hTf h00 ha haT hF0 hs1m hmem0
      have j1 := I1 t1 hmem1 vm Hh cm gH2
      rw [up_zero] at cz
      have j2 := I2 t0 hmem0 vz Hh cz gH1
      have hdiff : vm - vz = e0.sign * π := by
        rw [j1, j2, hms]
        ring
      have he1' : e1.sign = -e0.sign := by
        have h2 := h1.high
        have h3 : c + m * (P + β) + P * D1 = c + P * D0 + e0.sign * β := by
          rw [hme0]
          linear_combination P * hD10
        rw [h3] at h2
        have h4 := h0.pos
        have hP := h.pos
        rcases he0 with g | g <;> rcases he1 with g' | g' <;> rw [g] at h2 h4 ⊢ <;> rw [g'] at h2 ⊢ <;>
          first
          | (exfalso; linarith)
          | norm_num
      have hπ := Real.pi_pos
      rcases lt_or_gt_of_ne hs with hlt | hlt
      · obtain ⟨Ah, gA1, gA2⟩ := hxx s0 s1 hlt has1.le hs0T.le
        have k01 := E3hi s0 hs0m hlt Ah vm gA1 rm
        have k10 := E1lo s1 hs1m hlt Ah vz gA2 rz
        rcases he0 with g | g <;> rw [k01, k10, g] at hdiff <;> linarith
      · obtain ⟨Ah, gA1, gA2⟩ := hxx s1 s0 hlt has0.le hs1T.le
        have k10 := E1hi s1 hs1m hlt Ah vz gA1 rz
        have k01 := E3lo s0 hs0m hlt Ah vm gA2 rm
        rw [k01, k10, he1'] at hdiff
        rcases he0 with g | g <;> rw [g] at hdiff <;> linarith

/-- The event is not on the lift of the contact. -/
theorem end_zero (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0)
    (h1 : Event P β c x y Sx Sy t0 0 s1 t1 e1 D1) : False :=
  end_all h h0 h1

/-- The event is not on another lift. -/
theorem end_deck (h : Lines P β c x y Sx Sy) (h0 : Start P c x y Sx Sy s0 t0 e0 D0) {m : ℤ} (_hm : m ≠ 0)
    (h1 : Event P β c x y Sx Sy t0 m s1 t1 e1 D1) : False :=
  end_all h h0 h1

end IGBlueprint.NoCross
