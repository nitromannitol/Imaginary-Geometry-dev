import IGBlueprint.Lib.N37_1FinSheet

/-!
# Node 37.1, step `CountStep`: the source and one wall

`noArc_wall`: at a common point the source is on some sheet, where the wall has an angle which is not the angle of the source.
`piece_count`: a piece of the wall in the disc is a flow path of the plane conic field `H`, so the crossings with the source are at
most `⌈period / r⌉` (node 29.12). `countStep`: finitely many pieces cover all visits of the wall to a compact set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N37_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N31_6Fin (turn exists_turn)

variable {L : Lab} {U N : Window} {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)}
  {F : WPField (sd p.q).r → PlaneRay} {φ : ℝ} {w : ℂ} {h : Fld U} {g H : PlaneField} {Φ : WPField p.r → PlaneRay}
  {S : ℝ → PlaneField → Ray}

/-- The source has no common arc with the wall in the disc. -/
theorem noArc_wall (hp : p.good) (hφ : Generic p φ) (hL : L.ok U) (hg : Gd hk hG F φ w g) (hf : Fits p.q p h L g) (i : ℕ)
    (hH : ∀ i : ℤ, Pln hk hG F (φ + i * period p.q / p.σ) w Φ S 0 H) (hLN : L.win ≤ N) (hNU : N ≤ U)
    (hc : fieldCongr p.r (restrictField N h) (restrictField N H)) :
    NoArc (pos (con Φ 0 H) 0) (ln F φ (sk w i) g) (points L.win) := by
  intro s t hst hsL
  have hσ := (σ_pos hp hk.2).ne'
  set W := ln F φ (sk w i) g with hW
  have hWc : Continuous W := (hg.rd i).ridge.cont
  have hx : W t ∈ points L.win := hst ▸ hsL
  have hpath := (hH 0).path
  set ℓ := pl p S H (0 * p.σ) with hℓ
  have hs0 : Complex.exp (ℓ s) = W t := by rw [← hst, ← hpath]; rfl
  have hlog0 : Complex.exp (L.sh.log (W t)) = W t := by
    rw [hL.over.2 _ hx]; exact sub_zero _
  obtain ⟨n, hn⟩ := exists_turn (hs0.trans hlog0.symm)
  -- the logarithm of the wall on this sheet
  let u : ℝ → ℂ := fun r => L.sh.log (W r) + turn n
  have hnear : ∀ᶠ r in 𝓝 t, W r ∈ points L.win := hWc.continuousAt.preimage_mem_nhds (L.win.isOpen.mem_nhds hx)
  have hexu : ∀ᶠ r in 𝓝 t, W r = ex u r := hnear.mono fun r hr => by
    show W r = Complex.exp (L.sh.log (W r) + turn n)
    rw [IGBlueprint.Lib.N31_6Fin.exp_turn, hL.over.2 _ hr]; exact (sub_zero _).symm
  have hgm : Germ (ex u) W t t := germ_of_eq hexu
  have hut : Complex.exp (u t) = W t := (hexu.self_of_nhds).symm
  have hfl := fl_up hL hg hf n (i := i) hgm (hut ▸ hx) (by rw [hut])
  obtain ⟨j, hj⟩ := hc
  have hfl' := hfl.transfer hNU hj (hut ▸ hLN hx)
  -- the rule
  have h0 : (0 : ℝ) * p.σ ∈ Hts p (0 * p.σ) ((φ + (-n : ℤ) * period p.q / p.σ) * p.σ) := mem_hts₀ _ _
  have hrule := (hH (-n)).rule _ h0 (n - j)
  have ea : angUp p φ n + (-j : ℤ) * p.r / p.σ = φ + (-n : ℤ) * period p.q / p.σ + (n - j : ℤ) * p.r / p.σ := by
    rw [angUp_eq hp hk]; push_cast; ring
  rw [ea] at hfl'
  have hcon := hrule u t hfl' s (show ℓ s = u t by rw [hn])
  have hNR := hcon.2 (by
    rintro ⟨m, hm⟩
    have e : ang p (0 * p.σ) * p.σ + idx p (0 * p.σ) * p.r = 0 := by rw [ang_idx hp hk.2, zero_mul]
    rw [e] at hm
    refine hφ (j - n) (n - m) ?_
    have h1 : (φ + (-n : ℤ) * period p.q / p.σ + (n - j : ℤ) * p.r / p.σ) * p.σ =
        φ * p.σ + (-n : ℤ) * period p.q + (n - j : ℤ) * p.r := by field_simp
    rw [h1] at hm
    push_cast at hm ⊢; linarith)
  have hsrc : ex (lf p S H (ang p (0 * p.σ)) (idx p (0 * p.σ))) = pos (con Φ 0 H) 0 := hpath
  rw [hsrc] at hNR
  have hfin := NR.germ (Germ.refl _ s) (Germ.symm hgm) hNR
  exact ⟨hfin.out, hfin.rev⟩

/-- **The crossings of the source with one piece of the wall in the disc.** `ς` is the time on the piece. -/
theorem piece_count (hp : p.good) (hL : L.ok U) (hg : Gd hk hG F φ w g) (hf : Fits p.q p h L g) (i : ℕ)
    (hH : Pln hk hG F φ w Φ S 0 H) (hLN : L.win ≤ N) (hNU : N ≤ U)
    (hc : fieldCongr p.r (restrictField N h) (restrictField N H)) {ς : ℝ → ℝ} (hςc : Continuous ς) (hςm : StrictMono ς)
    (hin : ∀ x, ln F φ (sk w i) g (ς x) ∈ points L.win) :
    {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) (ln F φ (sk w i) g) q.1 q.2 ∧ q.2 ∈ range ς}.encard ≤
      (⌈period p.q / p.r⌉₊ : ℕ∞) := by
  set W := ln F φ (sk w i) g with hW
  have hWc : Continuous W := (hg.rd i).ridge.cont
  let b : ℝ → ℂ := fun x => L.sh.log (W (ς x))
  have hb : ∀ x, Complex.exp (b x) = W (ς x) := fun x => by
    show Complex.exp (L.sh.log (W (ς x))) = _
    rw [hL.over.2 _ (hin x)]; exact sub_zero _
  have hbc : Continuous b := hL.over.1.continuousOn.comp_continuous (hWc.comp hςc) hin
  have hgm : ∀ x, Germ (ex b) W x (ς x) := fun x =>
    ⟨1, one_pos, ς, rfl, hςc.continuousOn, hςm.strictMonoOn _, fun r _ => (hb r).symm⟩
  obtain ⟨j, hj⟩ := hc
  have hfl : ∀ x, Fl hk hG F (φ + (-j : ℤ) * p.r / p.σ) w p H b x := fun x => by
    refine (fl_of hL hg hf (hgm x) (hb x ▸ hin x) ?_).transfer hNU hj (hb x ▸ hLN (hin x))
    rw [hb]
  refine le_trans ?_ (pln_count hp hH hbc hfl)
  choose! τ hτ using fun (t : ℝ) (ht : t ∈ range ς) => ht
  refine encard_le_encard_of_injOn (f := fun q => (q.1, τ q.2)) ?_ ?_
  · rintro ⟨s, t⟩ ⟨h1, h2⟩
    have h3 := hgm (τ t)
    rw [hτ t h2] at h3
    exact h1.germ (Germ.refl _ s) (Germ.symm h3)
  · rintro ⟨s, t⟩ ⟨-, h2⟩ ⟨s', t'⟩ ⟨-, h2'⟩ heq
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 heq
    have h4 : τ t = τ t' := h4
    exact Prod.ext h3 (by rw [← hτ t h2, ← hτ t' h2', h4])

theorem range_ioo {a b : ℝ} (hab : a < b) : ∃ ς : ℝ → ℝ, Continuous ς ∧ StrictMono ς ∧ range ς = Ioo a b := by
  have h : 0 < b - a := by linarith
  refine ⟨fun x => a + N29_12Fin.stretch (b - a) x, continuous_const.add (stretch_cont _),
    fun x y hxy => by have := stretch_mono h hxy; show a + _ < a + _; linarith, ?_⟩
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    have := stretch_mem h x
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · intro ht
    obtain ⟨x, hx⟩ := exists_stretch h (t := t - a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨x, by show a + N29_12Fin.stretch (b - a) x = t; rw [hx]; ring⟩

theorem range_iio (b : ℝ) : ∃ ς : ℝ → ℝ, Continuous ς ∧ StrictMono ς ∧ range ς = Iio b := by
  refine ⟨fun x => b - Real.exp (-x), by fun_prop, fun x y hxy => ?_, ?_⟩
  · have := Real.exp_lt_exp.2 (neg_lt_neg hxy); show b - _ < b - _; linarith
  · ext t
    constructor
    · rintro ⟨x, rfl⟩; exact sub_lt_self _ (Real.exp_pos _)
    · intro ht
      have ht : 0 < b - t := sub_pos.2 ht
      exact ⟨-Real.log (b - t), by show b - Real.exp (- -_) = t; rw [neg_neg, Real.exp_log ht]; ring⟩

/-- **Step `CountStep`.** -/
theorem countStep : CountStep := by
  intro p hk hG F φ Φ S hp hφ U h L g hL hg hf v hv K hKL hK
  -- the seed is in the list
  obtain ⟨i, hi⟩ : ∃ i, sk 0 i = v := by
    obtain ⟨-, m, a, b, rfl⟩ := hv
    obtain ⟨n, hn⟩ := rs_range ((a / 2 ^ m : ℚ), (b / 2 ^ m : ℚ))
    refine ⟨n + 1, hn.trans ?_⟩
    apply Complex.ext
    · have : ((2 : ℂ) ^ m) = ((2 ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_re]; simp [ratC]
    · have : ((2 : ℂ) ^ m) = ((2 ^ m : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.div_ofReal_im]; simp [ratC]
  subst hi
  set W := ln F φ (sk 0 i) g with hW
  have hR := (hg.rd i).ridge
  let Ok : PlaneField → Prop := fun H => ∃ N : Window, (∀ i : ℤ, Pln hk hG F (φ + i * period p.q / p.σ) 0 Φ S 0 H) ∧
    L.win ≤ N ∧ N ≤ U ∧ fieldCongr p.r (restrictField N h) (restrictField N H)
  let P : Set ℝ → Prop := fun B => ∃ M : ℕ, ∀ H, Ok H →
    {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) W q.1 q.2 ∧ W q.2 ∈ K ∧ q.2 ∈ B}.encard ≤ (M : ℕ∞)
  have mono : ∀ A B : Set ℝ, A ⊆ B → P B → P A := fun A B hAB ⟨M, hM⟩ =>
    ⟨M, fun H hH => by
      have h1 : {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) W q.1 q.2 ∧ W q.2 ∈ K ∧ q.2 ∈ A} ⊆
        {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) W q.1 q.2 ∧ W q.2 ∈ K ∧ q.2 ∈ B} := fun q hq => ⟨hq.1, hq.2.1, hAB hq.2.2⟩
      exact (encard_le_encard h1).trans (hM H hH)⟩
  have union : ∀ A B : Set ℝ, P A → P B → P (A ∪ B) := by
    rintro A B ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', fun H hH => ?_⟩
    refine le_trans (encard_le_encard ?_) ((encard_union_le _ _).trans ((add_le_add (hM H hH) (hM' H hH)).trans
      (by push_cast; exact le_rfl)))
    rintro q ⟨h1, h2, h3 | h3⟩
    · exact Or.inl ⟨h1, h2, h3⟩
    · exact Or.inr ⟨h1, h2, h3⟩
  have off : ∀ B : Set ℝ, (∀ t ∈ B, W t ∉ K) → P B := fun B hB => ⟨0, fun H _ => by
    rw [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero]
    exact eq_empty_of_forall_notMem fun q hq => hB _ hq.2.2 hq.2.1⟩
  have piece : ∀ ς : ℝ → ℝ, Continuous ς → StrictMono ς → (∀ t ∈ range ς, W t ∈ points L.win) → P (range ς) :=
    fun ς h1 h2 h3 => ⟨⌈period p.q / p.r⌉₊, fun H ⟨N, hH, hLN, hNU, hc⟩ => by
      have h4 := hH 0
      rw [show φ + ((0 : ℤ) : ℝ) * period p.q / p.σ = φ by simp] at h4
      have h5 : {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) W q.1 q.2 ∧ W q.2 ∈ K ∧ q.2 ∈ range ς} ⊆
        {q : ℝ × ℝ | XP (pos (con Φ 0 H) 0) W q.1 q.2 ∧ q.2 ∈ range ς} := fun q hq => ⟨hq.1, hq.2.2⟩
      exact (encard_le_encard h5).trans
        (piece_count hp hL hg hf i h4 hLN hNU hc h1 h2 fun x => h3 _ ⟨x, rfl⟩)⟩
  -- the late times
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, ∀ t ≥ T₁, W t ∉ K := eventually_atTop.1
    (hR.top.eventually (Bornology.isBounded_def.1 hK.isBounded))
  -- the early times
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, P (Iio T₀) := by
    by_cases hvK : sk 0 i ∈ K
    · obtain ⟨T, hT⟩ := eventually_atBot.1 (hR.bot.eventually (L.win.isOpen.mem_nhds (hKL hvK)))
      obtain ⟨ς, h1, h2, h3⟩ := range_iio T
      exact ⟨T, h3 ▸ piece ς h1 h2 fun t ht => hT t (by rw [h3] at ht; exact ht.le)⟩
    · obtain ⟨T, hT⟩ := eventually_atBot.1 (hR.bot.eventually (hK.isClosed.isOpen_compl.mem_nhds hvK))
      exact ⟨T, off _ fun t ht => hT t (le_of_lt ht)⟩
  have hmid : P (Icc T₀ T₁) := by
    refine isCompact_Icc.induction_on (off ∅ fun t ht => ht.elim) (fun A B hAB => mono A B hAB)
      (fun A B hA hB => union A B hA hB) fun t _ => ?_
    by_cases htK : W t ∈ K
    · have h1 : W ⁻¹' points L.win ∈ 𝓝 t := hR.cont.continuousAt.preimage_mem_nhds (L.win.isOpen.mem_nhds (hKL htK))
      obtain ⟨a, b, hab, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
      obtain ⟨ς, h3, h4, h5⟩ := range_ioo (hab.1.trans hab.2)
      exact ⟨Ioo a b, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hab.1 hab.2), h5 ▸ piece ς h3 h4 fun t ht => h2 (h5 ▸ ht)⟩
    · exact ⟨W ⁻¹' Kᶜ, mem_nhdsWithin_of_mem_nhds
        (hR.cont.continuousAt.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds htK)), off _ fun t ht => ht⟩
  obtain ⟨M, hM⟩ := union _ _ (union _ _ hT₀ hmid) (off (Ici T₁) hT₁)
  refine ⟨M, fun H N hH hLN hNU hc => ⟨noArc_wall hp hφ hL hg hf i hH hLN hNU hc, ?_⟩⟩
  refine le_trans (encard_le_encard ?_) (hM H ⟨N, hH, hLN, hNU, hc⟩)
  intro q hq
  refine ⟨hq.1, hq.2, ?_⟩
  rcases lt_or_ge q.2 T₀ with h1 | h1
  · exact Or.inl (Or.inl h1)
  rcases le_total q.2 T₁ with h2 | h2
  · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inr h2

end IGBlueprint.Lib.N37_1Fin
