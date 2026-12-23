import IGBlueprint.Lib.N29_13FinStr
import IGBlueprint.Lib.N29_13FinSym
import IGBlueprint.Lib.N29_13FinLin
import IGBlueprint.Lib.N29_12FinStrip
import IGBlueprint.Lib.N29_11FinStop
import IGBlueprint.Lib.N29_12FinArc

/-!
# Node 29.13: a path which has crossed a line for good crosses each translate beyond it at most once

`one_tail`: the path `z` is on the closed side `S'` of the line `l` up to the time `τ` and on the closed side `S` from then on. A
translate of the whole path which lies in the closed side `S` and `z` cross at most once.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N28_2FinPer (outer)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet SidePair)

/-- A clock which runs through an open interval. -/
theorem exists_theta {a c : ℝ} (hac : a < c) : ∃ θ : ℝ → ℝ, Continuous θ ∧ StrictMono θ ∧ (∀ x, θ x ∈ Ioo a c) ∧
    ∀ y ∈ Ioo a c, ∃ x, θ x = y := by
  have hπ := Real.pi_pos
  have hd : 0 < (c - a) / π := div_pos (by linarith) hπ
  have e : (c - a) / π * π = c - a := div_mul_cancel₀ _ hπ.ne'
  refine ⟨fun x => (a + c) / 2 + (c - a) / π * Real.arctan x, by fun_prop, fun x y hxy => ?_, fun x => ⟨?_, ?_⟩,
    fun y hy => ?_⟩
  · have := Real.arctan_strictMono hxy
    show _ + _ < _ + _
    nlinarith
  · have := Real.neg_pi_div_two_lt_arctan x
    show a < _ + _
    nlinarith
  · have := Real.arctan_lt_pi_div_two x
    show _ + _ < c
    nlinarith
  · have h1 : (y - (a + c) / 2) / ((c - a) / π) * ((c - a) / π) = y - (a + c) / 2 := div_mul_cancel₀ _ hd.ne'
    refine ⟨Real.tan ((y - (a + c) / 2) / ((c - a) / π)), ?_⟩
    show _ + _ = y
    rw [Real.arctan_tan]
    · linarith
    · rw [lt_div_iff₀ hd]; nlinarith [hy.1]
    · rw [div_lt_iff₀ hd]; nlinarith [hy.2]

theorem germ_theta {θ : ℝ → ℝ} (h1 : Continuous θ) (h2 : StrictMono θ) (x : ℝ → ℂ) (u : ℝ) :
    Germ (fun r => x (θ r)) x u (θ u) :=
  ⟨1, one_pos, θ, rfl, h1.continuousOn, h2.strictMonoOn _, fun _ _ => rfl⟩

theorem side_closure {l : ℝ → ℂ} (hl : ProperLine l) {S S' : Set ℂ} (hS : SidePair l S S') {x : ℂ}
    (h : x ∈ closure S) (h' : x ∈ closure S') : ∃ r, l r = x := by
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact mem_line hl h h'
  · exact mem_line hl h' h

theorem side_conn {l : ℝ → ℂ} (hl : ProperLine l) {S S' : Set ℂ} (hS : SidePair l S S') :
    IsPreconnected S' ∧ ¬ Bornology.IsBounded S' := by
  obtain ⟨-, -, -, -, h1, h2, ⟨Y, hY⟩, ⟨Y', hY'⟩⟩ := hl.sides
  rcases hS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨h2, fun h => ?_⟩
    obtain ⟨C, hC⟩ := h.exists_norm_le
    have h3 := hC _ (hY' (min Y' (-|C| - 1)) (min_le_left _ _))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h3
    have := min_le_right Y' (-|C| - 1)
    have := neg_le_abs (min Y' (-|C| - 1))
    have := le_abs_self C
    linarith
  · refine ⟨h1, fun h => ?_⟩
    obtain ⟨C, hC⟩ := h.exists_norm_le
    have h3 := hC _ (hY (max Y (|C| + 1)) (le_max_left _ _))
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h3
    have := le_max_right Y (|C| + 1)
    have := le_abs_self (max Y (|C| + 1))
    have := le_abs_self C
    linarith

/-- The path is also simple a little before the time `τ`, on compact pieces. -/
theorem inj_before {z : ℝ → ℂ} (hz : Continuous z) (hloc : ∀ t, ∃ d > 0, InjOn z (ball t d)) {τ : ℝ}
    (hinj : InjOn z (Ici τ)) (T : ℝ) : ∃ τ₀ < τ, τ - 1 ≤ τ₀ ∧ InjOn z (Icc τ₀ T) := by
  obtain ⟨d, hd, hi⟩ := hloc τ
  have hC : IsClosed (z '' Icc (τ + d / 2) T) := (isCompact_Icc.image hz).isClosed
  have h0 : z τ ∉ z '' Icc (τ + d / 2) T := by
    rintro ⟨r, hr, he⟩
    have := hinj (mem_Ici.2 (by linarith [hr.1])) self_mem_Ici he
    linarith [hr.1]
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff.1 (hz.continuousAt (hC.isOpen_compl.mem_nhds h0))
  let ε := min 1 (min (d / 2) (η / 2))
  have hε : 0 < ε := lt_min one_pos (lt_min (by linarith) (by linarith))
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ η / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ x y, x ∈ Icc (τ - ε) T → y ∈ Icc (τ - ε) T → x < y → z x ≠ z y := fun x y hx hy hxy he => by
    rcases le_or_gt τ x with h | h
    · exact hxy.ne (hinj h (h.trans hxy.le) he)
    · rcases lt_or_ge y (τ + d / 2) with h' | h'
      · refine hxy.ne (hi ?_ ?_ he)
        · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1]
        · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1]
      · exact h1 (show dist x τ < η by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1])
          (he ▸ mem_image_of_mem z ⟨h', hy.2⟩)
  refine ⟨τ - ε, by linarith, by linarith, fun x hx y hy he => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact absurd he (key x y hx hy h)
  · exact h
  · exact absurd he.symm (key y x hy hx h)

/-- The first visit to a circle. -/
theorem first_visit {q : ℝ → ℂ} (hq : Continuous q) {τ R : ℝ} (h0 : ‖q τ‖ < R) (h1 : ∃ t ≥ τ, R < ‖q t‖) :
    ∃ T > τ, ‖q T‖ = R ∧ ∀ r ∈ Ico τ T, ‖q r‖ < R := by
  let V : Set ℝ := Ici τ ∩ {r | R ≤ ‖q r‖}
  have hV : IsClosed V := isClosed_Ici.inter (isClosed_le continuous_const hq.norm)
  have hVb : BddBelow V := ⟨τ, fun r hr => hr.1⟩
  obtain ⟨t, ht, ht'⟩ := h1
  have hT := hV.csInf_mem ⟨t, ht, ht'.le⟩ hVb
  set T := sInf V
  have h2 : ∀ r ∈ Ico τ T, ‖q r‖ < R := fun r hr => not_le.1 fun h => absurd (csInf_le hVb ⟨hr.1, h⟩) (not_le.2 hr.2)
  have hlt : τ < T := lt_of_le_of_ne hT.1 fun h => by
    have := hT.2; rw [← h] at this; exact absurd h0 (not_lt.2 this)
  refine ⟨T, hlt, le_antisymm ?_ hT.2, h2⟩
  have h3 : Tendsto (fun r => ‖q r‖) (𝓝[<] T) (𝓝 ‖q T‖) := (hq.norm.tendsto T).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto h3 ?_
  filter_upwards [Ico_mem_nhdsLT hlt] with r hr using (h2 r hr).le

section Tail

variable {l z : ℝ → ℂ} {S S' : Set ℂ} {τ k D : ℝ} {i : ℤ}

theorem deck_cont (i : ℤ) : Continuous (deck i) := by
  have : deck i = fun z => z + ((2 * π * i : ℝ) : ℂ) * Complex.I := funext fun z => deck_eq i z
  rw [this]; exact continuous_id.add continuous_const

/-- Before the time `τ` there is no crossing. -/
theorem no_early (hl : ProperLine l) (hS : SidePair l S S') (hz : Continuous z) (h1 : ∀ r ≤ τ, z r ∈ closure S')
    (hi : ∀ r, deck i (z r) ∈ closure S) {s t : ℝ} (hst : z s = deck i (z t)) (hs : s < τ) :
    ¬ XP (ex z) (ex z) s t ∧ ¬ XP (ex z) (ex z) t s := by
  obtain ⟨θ, t1, t2, t3, t4⟩ := exists_theta (show s - 1 < τ by linarith)
  obtain ⟨u, hu⟩ := t4 s ⟨by linarith, hs⟩
  let c : ℝ → ℂ := fun r => deck i (z r)
  have hc : Continuous c := (deck_cont i).comp hz
  have hexc : ex c = ex z := funext fun r => N29_1.exp_deck i _
  let b : ℝ → ℂ := fun r => z (θ r)
  have hb : Continuous b := hz.comp t1
  have hbS : range b ⊆ closure S' := by rintro _ ⟨r, rfl⟩; exact h1 _ (t3 r).2.le
  have hcS : range c ⊆ closure S := by rintro _ ⟨r, rfl⟩; exact hi r
  obtain ⟨r, hr⟩ := side_closure hl hS (x := z s) (by rw [hst]; exact hi t) (h1 s hs.le)
  have hrb : l r = b u := by rw [hr]; show z s = z (θ u); rw [hu]
  have hrc : l r = c t := hr.trans hst
  have hg : Germ (ex z) (ex b) s u := Germ.symm (hu ▸ germ_theta t1 t2 (ex z) u)
  have hS2 : SidePair l S' S := by
    rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  constructor
  · intro h
    refine no_cross_sep hl hb hc hrb hrc hS hbS hcS ?_
    rw [hexc]; exact h.germ hg (Germ.refl _ _)
  · intro h
    refine no_cross_sep hl hc hb hrc hrb hS2 hcS hbS ?_
    rw [hexc]; exact h.germ (Germ.refl _ _) hg

/-- **At most one crossing with a translate beyond the line.** -/
theorem one_tail (hl : ProperLine l) (hS : SidePair l S S') (hz : Continuous z) (hla : ∀ s, LocArc (ex z) s)
    (h1 : ∀ r ≤ τ, z r ∈ closure S') (h2 : ∀ r ≥ τ, z r ∈ closure S) (h3 : ∃ᶠ r in 𝓝[<] τ, z r ∈ S')
    (hloop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b))
    (hunb : ∀ τ, InjOn z (Ici τ) → ∀ K : Set ℂ, IsCompact K → ∃ t ≥ τ, z t ∉ K)
    (hi : ∀ r, deck i (z r) ∈ closure S) (hR : ∀ s u, z s = deck i (z u) → NR k D (ex z) (ex z) s u) :
    {q : ℝ × ℝ | z q.1 = deck i (z q.2) ∧ (XP (ex z) (ex z) q.1 q.2 ∨ XP (ex z) (ex z) q.2 q.1)}.Subsingleton := by
  obtain ⟨hSo, hS'o, hdis, -⟩ := hS.props hl
  have hloc : ∀ t, ∃ d > 0, InjOn z (ball t d) := fun t => by
    obtain ⟨d, hd, -, h⟩ := hla t
    refine ⟨d, hd, fun x hx y hy he => h ?_ ?_ (congrArg Complex.exp he)⟩
    · rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall hx
    · rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall hy
  obtain ⟨hS'c, hS'u⟩ := side_conn hl hS
  have hinj : InjOn z (Ici τ) := simple_after hz hloc hS'c hS'u
    (fun r hr h => Set.disjoint_left.1 (hdis.symm.closure_right hS'o) h (h2 r hr)) h3 hloop
  obtain ⟨G, hG⟩ := exists_str hl hS
  have hGS : ∀ x ∈ closure S, 0 ≤ (G x).im := fun x hx => by
    have hc : IsClosed {x | 0 ≤ (G x).im} := isClosed_le continuous_const (Complex.continuous_im.comp G.continuous)
    exact closure_minimal (fun y hy => ((hG y).1.1 hy).le) hc hx
  rintro ⟨s, t⟩ ⟨a1, a2⟩ ⟨s', t'⟩ ⟨a1', a2'⟩
  dsimp only at a1 a2 a1' a2'
  have hsτ : τ ≤ s := not_lt.1 fun h => a2.elim (no_early hl hS hz h1 hi a1 h).1 (no_early hl hS hz h1 hi a1 h).2
  have hsτ' : τ ≤ s' := not_lt.1 fun h =>
    a2'.elim (no_early hl hS hz h1 hi a1' h).1 (no_early hl hS hz h1 hi a1' h).2
  -- the translate on a bounded time interval
  set a := min t t' - 1
  set c := max t t' + 1
  have t0 : t ∈ Ioo a c := ⟨by linarith [min_le_left t t'], by linarith [le_max_left t t']⟩
  have t0' : t' ∈ Ioo a c := ⟨by linarith [min_le_right t t'], by linarith [le_max_right t t']⟩
  obtain ⟨θ, t1, t2, t3, t4⟩ := exists_theta (t0.1.trans t0.2)
  have hdz : Continuous fun r => deck i (z r) := (deck_cont i).comp hz
  let b : ℝ → ℂ := fun r => deck i (z (θ r))
  have hb : Continuous b := hdz.comp t1
  have hexb : ex b = fun r => ex z (θ r) := funext fun r => N29_1.exp_deck i _
  have hgb : ∀ u, Germ (ex b) (ex z) u (θ u) := fun u => by rw [hexb]; exact germ_theta t1 t2 (ex z) u
  -- the radius
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := a) (b := c)).exists_bound_of_continuousOn
    (G.continuous.comp hdz).continuousOn
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc (a := τ - 1) (b := max s s')).exists_bound_of_continuousOn
    (G.continuous.comp hz).continuousOn
  set R := max R₁ R₂ + 1
  have r1 : R₁ < R := by linarith [le_max_left R₁ R₂]
  have r2 : R₂ < R := by linarith [le_max_right R₁ R₂]
  have hqc : Continuous fun r => G (z r) := G.continuous.comp hz
  have r3 : ∀ r ∈ Icc (τ - 1) (max s s'), ‖G (z r)‖ < R := fun r hr => (hR₂ r hr).trans_lt r2
  obtain ⟨T, hT, hTR, hTb⟩ := first_visit hqc (r3 τ ⟨by linarith, hsτ.trans (le_max_left _ _)⟩) (by
    obtain ⟨t, ht, h⟩ := hunb τ hinj (G ⁻¹' closedBall 0 R) (G.isCompact_preimage.2 (isCompact_closedBall _ _))
    exact ⟨t, ht, by simpa using h⟩)
  have hsT : max s s' < T := not_le.1 fun h => (r3 T ⟨by linarith, h⟩).ne hTR
  -- the line through the path
  obtain ⟨τ₀, n1, n2, n3⟩ := inj_before hz hloc hinj T
  obtain ⟨m, f, m1, m2, m3, m4, m5, m6, m7⟩ := exists_line (q := fun r => G (z r)) (τ₀ := τ₀) hqc (by
      obtain ⟨r, hr, hr1⟩ := (h3.and_eventually (Ioo_mem_nhdsLT n1)).exists
      exact ⟨r, ⟨hr1.1.le, hr1.2.le⟩, (hG _).2.1 hr⟩) (fun r hr => hGS _ (h2 r hr)) hT
    (fun x hx y hy he => n3 hx hy (G.injective he)) (fun r hr => by
      rcases lt_or_ge r τ with h | h
      · exact r3 r ⟨n2.trans hr.1, h.le.trans (hsτ.trans (le_max_left _ _))⟩
      · exact hTb r ⟨h, hr.2⟩) hTR
  let A : ℂ ≃ₜ ℂ := G.trans (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero))
  let g : ℝ → ℂ := fun r => G.symm (f r)
  have hg : Continuous g := G.symm.continuous.comp m3
  have hGg : ∀ r, G (g r) = f r := fun r => G.apply_symm_apply _
  have hf : ProperLine (A ∘ g) := by
    have : A ∘ g = fun s => -Complex.I * f s := funext fun r => by
      show -Complex.I * G (g r) = _
      rw [hGg]
    rw [this]; exact m4
  have hgz : ∀ r ∈ Icc m T, g r = z r := fun r hr => by
    show G.symm (f r) = _
    rw [m5 r hr, G.symm_apply_apply]
  have hgg : ∀ r ∈ Ioo m T, Germ (ex g) (ex z) r r := fun r hr => germ_of_eq (by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with q hq
    show Complex.exp (z q) = Complex.exp (g q)
    rw [hgz q ⟨hq.1.le, hq.2.le⟩])
  have hcon : ∀ r u, g r = b u → r ∈ Ioo m T := fun r u h => by
    have h4 : f r = G (b u) := by rw [← h, hGg]
    refine ⟨not_le.1 fun h5 => ?_, not_le.1 fun h5 => ?_⟩
    · exact absurd (hGS _ (hi (θ u))) (not_le.2 (h4 ▸ m6 r h5))
    · have h6 : ‖f r‖ < R := by rw [h4]; exact (hR₁ _ (Ioo_subset_Icc_self (t3 u))).trans_lt r1
      rcases h5.eq_or_lt with h7 | h7
      · rw [← h7, m5 T ⟨(m2.trans hT).le, le_rfl⟩] at h6; exact h6.ne hTR
      · exact lt_asymm h6 (m7 r h7)
  have hNR : ∀ r u, g r = b u → NR k D (ex g) (ex b) r u := fun r u h => by
    have h4 := hcon r u h
    refine NR.germ (hgg r h4) (hgb u) (hR r (θ u) ?_)
    rw [← hgz r ⟨h4.1.le, h4.2.le⟩]; exact h
  have hga : ∀ r, LocArc (ex g) r := fun r => by
    have h4 := locArc_chart (A := A.symm) (b := A ∘ g) (A.continuous.comp hg)
      (fun r => by rw [← prj_zero]; exact locArc_line hf 0 r) r
    have h5 : A.symm ∘ (A ∘ g) = g := funext fun r => A.symm_apply_apply _
    rwa [h5] at h4
  have hbl : ∀ u, LocArc (ex b) u := fun u => locArc_of_germ (hgb u) (hla _)
  -- the two crossings
  have key : ∀ s₁ t₁, z s₁ = deck i (z t₁) → (XP (ex z) (ex z) s₁ t₁ ∨ XP (ex z) (ex z) t₁ s₁) → s₁ ∈ Ioo m T →
      t₁ ∈ Ioo a c → ∃ u, θ u = t₁ ∧ g s₁ = b u ∧ XP (ex g) (ex b) s₁ u := fun s₁ t₁ c1 c2 c3 c4 => by
    obtain ⟨u, hu⟩ := t4 t₁ c4
    have h4 : g s₁ = b u := by
      rw [hgz s₁ ⟨c3.1.le, c3.2.le⟩, c1]; show _ = deck i (z (θ u)); rw [hu]
    have g1 : Germ (ex z) (ex g) s₁ s₁ := Germ.symm (hgg s₁ c3)
    have g2 : Germ (ex z) (ex b) t₁ u := Germ.symm (hu ▸ hgb u)
    refine ⟨u, hu, h4, c2.elim (fun h => h.germ g1 g2) fun h => ?_⟩
    exact symm_chart hf hg hb hbl hga hNR h4 (h.germ g2 g1)
  obtain ⟨u, hu, d1, d2⟩ := key s t a1 a2 ⟨m2.trans_le hsτ, (le_max_left _ _).trans_lt hsT⟩ t0
  obtain ⟨u', hu', d1', d2'⟩ := key s' t' a1' a2' ⟨m2.trans_le hsτ', (le_max_right _ _).trans_lt hsT⟩ t0'
  have h6 := one_chart hf hg hb hbl hga hNR (show (s, u) ∈ _ from ⟨d1, d2⟩) (show (s', u') ∈ _ from ⟨d1', d2'⟩)
  obtain ⟨e1, e2⟩ := Prod.mk.inj h6
  rw [← hu, ← hu', e1, e2]

end Tail

end IGBlueprint.Lib.N29_13Fin
