import IGBlueprint.Lib.PrintedEscapeSimple

/-!
# The end of the argument: two meetings with a second line

A second path `Y`, which starts off the loop and runs into it, is followed backwards as far as it
goes on the loop (`back_meet`). There it meets the loop without having shared anything with it, and
runs on along it. The same happens one period of the loop later (`two_meets`), with the angle of the
receiver larger by the turning of the loop (`turn_transfer`). The contact rule makes both height
differences zero, and their difference is the period of the heights times the turning number.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.PrintedEscape

open IGBlueprint IGBlueprint.Lib.N28_2Fin
open scoped Real

/-! ### Following backwards -/

/-- Two increasing lifts of one path through a locally injective path, equal at the end, are
equal. -/
theorem lift_eq {l Y : ℝ → ℂ} {σ σ' : ℝ → ℝ} {t tb : ℝ}
    (loc : ∀ s, ∃ d > 0, InjOn l (Icc (s - d) (s + d)))
    (c : ContinuousOn σ (Icc t tb)) (c' : ContinuousOn σ' (Icc t tb))
    (h : ∀ q ∈ Icc t tb, l (σ q) = Y q) (h' : ∀ q ∈ Icc t tb, l (σ' q) = Y q)
    (e : σ tb = σ' tb) : EqOn σ σ' (Icc t tb) := by
  intro q hq
  have htb : t ≤ tb := hq.1.trans hq.2
  have : PreconnectedSpace (Icc t tb) := Subtype.preconnectedSpace isPreconnected_Icc
  set A : Set (Icc t tb) := {x | σ x = σ' x} with hA
  have hcl : IsClosed A := isClosed_eq c.restrict c'.restrict
  have hop : IsOpen A := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨d, hd, hi⟩ := loc (σ x)
    have hn : Icc (σ x - d) (σ x + d) ∈ 𝓝 (σ x) := Icc_mem_nhds (by linarith) (by linarith)
    have h1 : ∀ᶠ y : Icc t tb in 𝓝 x, σ y ∈ Icc (σ x - d) (σ x + d) :=
      (c.restrict.tendsto x).eventually hn
    have h2 : ∀ᶠ y : Icc t tb in 𝓝 x, σ' y ∈ Icc (σ x - d) (σ x + d) := by
      have hn' : Icc (σ x - d) (σ x + d) ∈ 𝓝 (σ' x) := by rw [← show σ x = σ' x from hx]; exact hn
      exact (c'.restrict.tendsto x).eventually hn'
    filter_upwards [h1, h2] with y y1 y2
    exact hi y1 y2 ((h y y.2).trans (h' y y.2).symm)
  have hne : A.Nonempty := ⟨⟨tb, htb, le_rfl⟩, e⟩
  have := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  have hm : (⟨q, hq⟩ : Icc t tb) ∈ A := by rw [this]; trivial
  exact hm

/-- **The first time of the last visit.** A path which starts off a periodic path and runs along it
near a time `tb` has a time `t1` from which on it runs along it up to `tb`, and before which it did
not. -/
theorem back_meet {l Y : ℝ → ℂ} {τ tb e : ℝ} {σ0 : ℝ → ℝ} (lc : Continuous l)
    (per : Function.Periodic l τ) (τpos : 0 < τ)
    (loc : ∀ s, ∃ d > 0, InjOn l (Icc (s - d) (s + d))) (yc : Continuous Y)
    (h0 : ∀ r, l r ≠ Y 0) (he0 : 0 ≤ e) (he : e < tb) (c0 : ContinuousOn σ0 (Icc e tb))
    (m0 : StrictMonoOn σ0 (Icc e tb)) (p0 : ∀ q ∈ Icc e tb, l (σ0 q) = Y q) :
    ∃ t1 : ℝ, ∃ σ : ℝ → ℝ, 0 < t1 ∧ t1 < tb ∧ σ tb = σ0 tb ∧ ContinuousOn σ (Icc t1 tb) ∧
      StrictMonoOn σ (Icc t1 tb) ∧ (∀ q ∈ Icc t1 tb, l (σ q) = Y q) ∧
      ∀ v, 0 < v → v < t1 → ∀ σ' : ℝ → ℝ, ContinuousOn σ' (Icc v t1) →
        StrictMonoOn σ' (Icc v t1) → σ' t1 = σ t1 → ¬ ∀ q ∈ Icc v t1, l (σ' q) = Y q := by
  set b := σ0 tb with hb
  set S : Set ℝ := {t | 0 ≤ t ∧ t ≤ tb ∧ ∃ σ : ℝ → ℝ, σ tb = b ∧ ContinuousOn σ (Icc t tb) ∧
    StrictMonoOn σ (Icc t tb) ∧ ∀ q ∈ Icc t tb, l (σ q) = Y q} with hS
  have heS : e ∈ S := ⟨he0, he.le, σ0, rfl, c0, m0, p0⟩
  have hbd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  have hne : S.Nonempty := ⟨e, heS⟩
  set t1 := sInf S with ht1
  have h1e : t1 ≤ e := csInf_le hbd heS
  have h1tb : t1 < tb := h1e.trans_lt he
  have h10 : 0 ≤ t1 := le_csInf hne fun _ ht => ht.1
  -- the lifts glue
  have pick : ∀ q, t1 < q → q ≤ tb → ∃ σ : ℝ → ℝ, ∃ t, t < q ∧ σ tb = b ∧
      ContinuousOn σ (Icc t tb) ∧ StrictMonoOn σ (Icc t tb) ∧ ∀ x ∈ Icc t tb, l (σ x) = Y x := by
    intro q hq _
    obtain ⟨t, ⟨-, -, σ, h1, h2, h3, h4⟩, htq⟩ := exists_lt_of_csInf_lt hne hq
    exact ⟨σ, t, htq, h1, h2, h3, h4⟩
  choose! σs ts hts hsb hsc hsm hsp using pick
  set σg : ℝ → ℝ := fun q => σs q q with hσg
  have agree : ∀ q, t1 < q → q ≤ tb → EqOn σg (σs q) (Icc q tb) := by
    intro q hq hqtb x hx
    have hx1 : t1 < x := hq.trans_le hx.1
    have i1 : Icc x tb ⊆ Icc (ts q) tb := Icc_subset_Icc ((hts q hq hqtb).le.trans hx.1) le_rfl
    have i2 : Icc x tb ⊆ Icc (ts x) tb := Icc_subset_Icc (hts x hx1 hx.2).le le_rfl
    exact lift_eq loc ((hsc x hx1 hx.2).mono i2) ((hsc q hq hqtb).mono i1)
      (fun y hy => hsp x hx1 hx.2 y (i2 hy)) (fun y hy => hsp q hq hqtb y (i1 hy))
      ((hsb x hx1 hx.2).trans (hsb q hq hqtb).symm) ⟨le_rfl, hx.2⟩
  have gtb : σg tb = b := hsb tb h1tb le_rfl
  have gm : StrictMonoOn σg (Ioc t1 tb) := by
    intro x hx y hy hxy
    rw [agree x hx.1 hx.2 ⟨le_rfl, hx.2⟩, agree x hx.1 hx.2 ⟨hxy.le, hy.2⟩]
    exact hsm x hx.1 hx.2 ⟨(hts x hx.1 hx.2).le, hx.2⟩
      ⟨(hts x hx.1 hx.2).le.trans hxy.le, hy.2⟩ hxy
  have gp : ∀ q ∈ Ioc t1 tb, l (σg q) = Y q := fun q hq =>
    hsp q hq.1 hq.2 q ⟨(hts q hq.1 hq.2).le, hq.2⟩
  have gc : ∀ q, t1 < q → q ≤ tb → ContinuousOn σg (Icc q tb) := fun q hq hqtb =>
    ((hsc q hq hqtb).mono (Icc_subset_Icc (hts q hq hqtb).le le_rfl)).congr (agree q hq hqtb)
  -- the lifts stay bounded
  have gbd : ∃ M, ∀ q ∈ Ioc t1 tb, M ≤ σg q := by
    by_contra hc
    push_neg at hc
    have con : ∀ r, l r = Y t1 := by
      intro r
      by_contra hr
      have hε : 0 < ‖l r - Y t1‖ := norm_pos_iff.2 (sub_ne_zero.2 hr)
      obtain ⟨δ, hδ, hY⟩ := Metric.continuousAt_iff.1 yc.continuousAt _ hε
      set q0 := min tb (t1 + δ / 2) with hq0
      have hq01 : t1 < q0 := lt_min h1tb (by linarith)
      have hq0tb : q0 ≤ tb := min_le_left _ _
      -- below `q0` the lift takes values below every bound
      have : ∃ q ∈ Ioc t1 q0, σg q < σg q0 - τ := by
        obtain ⟨q, hq, hlt⟩ := hc (σg q0 - τ)
        refine ⟨q, ⟨hq.1, ?_⟩, hlt⟩
        by_contra h
        have := gm.monotoneOn ⟨hq01, hq0tb⟩ hq (not_le.1 h).le
        linarith
      obtain ⟨q, hq, hlt⟩ := this
      obtain ⟨y, hy, hly⟩ := per.exists_mem_Ioc τpos r (σg q0 - τ)
      have hy' : y ∈ Icc (σg q) (σg q0) := ⟨hlt.le.trans hy.1.le, by linarith [hy.2]⟩
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hq.2
        ((gc q hq.1 (hq.2.trans hq0tb)).mono (Icc_subset_Icc le_rfl hq0tb)) hy'
      have hx1 : t1 < x := hq.1.trans_le hx.1
      have hxd : dist x t1 < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have := hx.2.trans (min_le_right tb (t1 + δ / 2))
        linarith
      have := hY hxd
      rw [dist_eq_norm, ← gp x ⟨hx1, hx.2.trans hq0tb⟩, hxy, ← hly] at this
      exact lt_irrefl _ this
    obtain ⟨d, hd, hi⟩ := loc 0
    have h2 := hi (x₁ := 0) (x₂ := d) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      ((con 0).trans (con d).symm)
    linarith
  obtain ⟨M, hM⟩ := gbd
  have hIoc : (Ioc t1 tb).Nonempty := ⟨tb, h1tb, le_rfl⟩
  have gbd' : BddBelow (σg '' Ioc t1 tb) := ⟨M, by rintro _ ⟨q, hq, rfl⟩; exact hM q hq⟩
  set a1 := sInf (σg '' Ioc t1 tb) with ha1
  have lim : Tendsto σg (𝓝[>] t1) (𝓝 a1) := by
    have h := MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 h1tb)
      (gm.monotoneOn.mono Ioo_subset_Ioc_self) (gbd'.mono (image_mono Ioo_subset_Ioc_self))
    have e1 : sInf (σg '' Ioo t1 tb) = a1 := by
      refine le_antisymm ?_ (csInf_le_csInf gbd' ((nonempty_Ioo.2 h1tb).image _)
        (image_mono Ioo_subset_Ioc_self))
      refine le_csInf (hIoc.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨x, hx⟩ := nonempty_Ioo.2 hq.1
      have hxtb : x < tb := hx.2.trans_le hq.2
      exact (csInf_le (gbd'.mono (image_mono Ioo_subset_Ioc_self)) ⟨x, ⟨hx.1, hxtb⟩, rfl⟩).trans
        (gm.monotoneOn ⟨hx.1, hxtb.le⟩ hq hx.2.le)
    rwa [e1] at h
  set σ : ℝ → ℝ := fun q => if t1 < q then σg q else a1 with hσ
  have σg' : ∀ q, t1 < q → σ q = σg q := fun q hq => if_pos hq
  have σ1 : σ t1 = a1 := if_neg (lt_irrefl _)
  have a1lt : ∀ q ∈ Ioc t1 tb, a1 < σg q := by
    intro q hq
    obtain ⟨x, hx⟩ := nonempty_Ioo.2 hq.1
    exact (csInf_le gbd' ⟨x, ⟨hx.1, hx.2.le.trans hq.2⟩, rfl⟩).trans_lt
      (gm ⟨hx.1, hx.2.le.trans hq.2⟩ hq hx.2)
  have σm : StrictMonoOn σ (Icc t1 tb) := by
    intro x hx y hy hxy
    have hy1 : t1 < y := hx.1.trans_lt hxy
    rcases hx.1.lt_or_eq with h | h
    · rw [σg' x h, σg' y hy1]; exact gm ⟨h, hx.2⟩ ⟨hy1, hy.2⟩ hxy
    · rw [← h, σ1, σg' y hy1]; exact a1lt y ⟨hy1, hy.2⟩
  have σc : ContinuousOn σ (Icc t1 tb) := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · obtain ⟨q, hq1, hqx⟩ := exists_between h
      have hqtb : q ≤ tb := hqx.le.trans hx.2
      have h1 : ContinuousWithinAt σg (Icc t1 tb) x := by
        refine (gc q hq1 hqtb x ⟨hqx.le, hx.2⟩).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Ioi q, isOpen_Ioi, hqx, fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
      refine h1.congr_of_eventuallyEq ?_ (σg' x h)
      exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (Ioi_mem_nhds h) σg')
    · subst h
      have h1 : ContinuousWithinAt σ (Ioi t1) t1 := by
        show Tendsto σ (𝓝[>] t1) (𝓝 (σ t1))
        rw [σ1]
        exact lim.congr' (mem_of_superset self_mem_nhdsWithin fun q hq => (σg' q hq).symm)
      exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  have σp : ∀ q ∈ Icc t1 tb, l (σ q) = Y q := by
    intro q hq
    rcases hq.1.lt_or_eq with h | h
    · rw [σg' q h]; exact gp q ⟨h, hq.2⟩
    · rw [← h, σ1]
      have l1 : Tendsto (fun x => l (σg x)) (𝓝[>] t1) (𝓝 (l a1)) := (lc.tendsto a1).comp lim
      have l2 : Tendsto (fun x => l (σg x)) (𝓝[>] t1) (𝓝 (Y t1)) := by
        refine (yc.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [Ioc_mem_nhdsGT h1tb] with x hx using (gp x hx).symm
      exact tendsto_nhds_unique l1 l2
  have t1pos : 0 < t1 := by
    refine lt_of_le_of_ne h10 fun h => ?_
    have := σp t1 ⟨le_rfl, h1tb.le⟩
    rw [← h] at this
    exact h0 _ this
  refine ⟨t1, σ, t1pos, h1tb, (σg' tb h1tb).trans gtb, σc, σm, σp, ?_⟩
  intro v v0 hv σ' c' m' e' p'
  -- the two lifts glue to one which goes further back
  set σ2 : ℝ → ℝ := fun q => if q ≤ t1 then σ' q else σ q with hσ2
  have hIcc : Icc v tb = Icc v t1 ∪ Icc t1 tb := (Icc_union_Icc_eq_Icc hv.le h1tb.le).symm
  have eqL : EqOn σ2 σ' (Icc v t1) := fun q hq => if_pos hq.2
  have eqR : EqOn σ2 σ (Icc t1 tb) := by
    intro q hq
    by_cases h : q ≤ t1
    · have : q = t1 := le_antisymm h hq.1
      subst this
      rw [hσ2]; simp only [le_refl, if_true]; exact e'
    · exact if_neg h
  have hv2 : v ∈ S := by
    refine ⟨v0.le, (hv.trans h1tb).le, σ2, ?_, ?_, ?_, ?_⟩
    · rw [eqR ⟨h1tb.le, le_rfl⟩, σg' tb h1tb, gtb]
    · rw [hIcc]
      exact (c'.congr eqL).union_of_isClosed (σc.congr eqR) isClosed_Icc isClosed_Icc
    · rw [hIcc]
      exact (m'.congr eqL.symm).union (σm.congr eqR.symm) (isGreatest_Icc hv.le)
        (isLeast_Icc h1tb.le)
    · intro q hq
      rw [hIcc] at hq
      rcases hq with h | h
      · rw [eqL h]; exact p' q h
      · rw [eqR h]; exact σp q h
  exact absurd (csInf_le hbd hv2) (not_le.2 hv)

/-! ### The turning at two passes -/

/-- A continuous argument of the short chords of a periodic path changes by the turning number over
one period. -/
theorem turn_transfer {c : ℝ → ℂ} {τ δ s0 a h1 : ℝ} {θ : ℝ → ℝ} {P : ℝ × ℝ → ℝ} {j : ℤ}
    (cc : Continuous c) (per : Function.Periodic c τ) (τpos : 0 < τ) (δpos : 0 < δ)
    (short : ∀ s u, 0 < u → u ≤ δ → c (s + u) ≠ c s) (θc : Continuous θ)
    (θa : ∀ u, c (s0 + u + δ) - c (s0 + u) =
      ‖c (s0 + u + δ) - c (s0 + u)‖ * Complex.exp (θ u * Complex.I))
    (θt : θ τ - θ 0 = 2 * π * j) (h1pos : 0 < h1) (h1δ : h1 ≤ δ)
    (Pc : ContinuousOn P (Icc a (a + τ) ×ˢ Ioc 0 h1))
    (Pa : ∀ r ∈ Icc a (a + τ), ∀ h ∈ Ioc 0 h1,
      c (r + h) - c r = ‖c (r + h) - c r‖ * Complex.exp (P (r, h) * Complex.I)) :
    ∀ h ∈ Ioc 0 h1, P (a + τ, h) = P (a, h) + 2 * π * j := by
  set H : ℝ → ℝ := fun y => δ / (1 + y ^ 2) with hH
  have H0 : ∀ y, 0 < H y := fun y => div_pos δpos (by positivity)
  have Hle : ∀ y, H y ≤ δ := fun y => div_le_self δpos.le (by nlinarith)
  have Hc : Continuous H := continuous_const.div (by fun_prop) fun y => by positivity
  set G : ℝ × ℝ → ℂ := fun x => c (x.1 + H x.2) - c x.1 with hG
  have Gc : Continuous G :=
    (cc.comp (continuous_fst.add (Hc.comp continuous_snd))).sub (cc.comp continuous_fst)
  have G0 : ∀ x, G x ≠ 0 := fun x => sub_ne_zero.2 (short _ _ (H0 _) (Hle _))
  obtain ⟨Φ, Φc, Φa⟩ := exists_arg_plane Gc G0
  -- two arguments of one non-zero number differ by turns
  have turns : ∀ (z : ℂ) (x y : ℝ), z ≠ 0 → z = ‖z‖ * Complex.exp (x * Complex.I) →
      z = ‖z‖ * Complex.exp (y * Complex.I) → ∃ n : ℤ, x - y = n * (2 * π) := by
    intro z x y hz hx hy
    have e : Complex.exp (x * Complex.I) = Complex.exp (y * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) (hx.symm.trans hy)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have const : ∀ (A : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ), IsPreconnected A → ContinuousOn g A →
      (∀ x ∈ A, ∃ n : ℤ, g x = n * (2 * π)) → ∀ x ∈ A, ∀ y ∈ A, g x = g y := by
    intro A g hA hg hn x hx y hy
    by_contra hxy
    have key : ∀ x ∈ A, ∀ y ∈ A, g x < g y → False := by
      intro x hx y hy h
      obtain ⟨n, hn1⟩ := hn x hx
      obtain ⟨m, hm⟩ := hn y hy
      have pi2 : (0 : ℝ) < 2 * π := by positivity
      have hnm : n < m := by
        rw [hn1, hm] at h
        exact_mod_cast lt_of_mul_lt_mul_right h pi2.le
      have hle : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      have mid : ((n : ℝ) + 1 / 2) * (2 * π) ∈ Icc (g x) (g y) := by
        rw [hn1, hm]
        exact ⟨mul_le_mul_of_nonneg_right (by linarith) pi2.le,
          mul_le_mul_of_nonneg_right (by linarith) pi2.le⟩
      obtain ⟨z, hz, hgz⟩ := hA.intermediate_value hx hy hg mid
      obtain ⟨k, hk⟩ := hn z hz
      have e : (k : ℝ) = n + 1 / 2 := mul_right_cancel₀ pi2.ne' (hk.symm.trans hgz)
      have e2 : (2 * k : ℤ) = 2 * n + 1 := by
        have : (2 : ℝ) * k = 2 * n + 1 := by rw [e]; ring
        exact_mod_cast this
      omega
    rcases lt_or_gt_of_ne hxy with h | h
    exacts [key x hx y hy h, key y hy x hx h]
  -- the change of `Φ` over one period does not depend on the point
  set D : ℝ × ℝ → ℝ := fun x => Φ (x.1 + τ, x.2) - Φ x with hD
  have Dc : Continuous D :=
    (Φc.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub Φc
  have Gper : ∀ r y, G (r + τ, y) = G (r, y) := by
    intro r y
    simp only [hG]
    rw [add_right_comm, per, per]
  have Dn : ∀ x, ∃ n : ℤ, D x = n * (2 * π) := by
    rintro ⟨r, y⟩
    refine turns (G (r, y)) _ _ (G0 _) ?_ (Φa _)
    have := Φa (r + τ, y)
    rwa [Gper] at this
  have Dconst : ∀ x y, D x = D y := fun x y =>
    const univ D isPreconnected_univ Dc.continuousOn (fun z _ => Dn z) x trivial y trivial
  -- and it is the change of `θ`
  have Dθ : D (s0, 0) = 2 * π * j := by
    have HH : H 0 = δ := by simp [hH]
    set E : ℝ × ℝ → ℝ := fun x => Φ (s0 + x.1, 0) - θ x.1 with hE
    have Ec : Continuous E :=
      (Φc.comp ((continuous_const.add continuous_fst).prodMk continuous_const)).sub
        (θc.comp continuous_fst)
    have En : ∀ x, ∃ n : ℤ, E x = n * (2 * π) := by
      rintro ⟨u, y⟩
      refine turns (G (s0 + u, 0)) _ _ (G0 _) (Φa _) ?_
      simp only [hG, HH]
      exact θa u
    have := const univ E isPreconnected_univ Ec.continuousOn (fun z _ => En z) (τ, 0) trivial
      (0, 0) trivial
    simp only [hE, add_zero] at this
    simp only [hD]
    linarith
  intro h hh
  -- `P` follows `Φ` for short chords
  set y0 := Real.sqrt (δ / h1 - 1) with hy0
  have hδh1 : 1 ≤ δ / h1 := (one_le_div h1pos).2 h1δ
  have Hy : ∀ y, y0 ≤ y → H y ≤ h1 := by
    intro y hy
    have h2 : δ / h1 - 1 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy 2
      rwa [Real.sq_sqrt (by linarith)] at this
    have h3 : δ ≤ (y ^ 2 + 1) * h1 := (div_le_iff₀ h1pos).1 (by linarith)
    show δ / (1 + y ^ 2) ≤ h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set B : Set (ℝ × ℝ) := Icc a (a + τ) ×ˢ Ici y0 with hB
  have Bc : IsPreconnected B := isPreconnected_Icc.prod isPreconnected_Ici
  set R : ℝ × ℝ → ℝ := fun x => P (x.1, H x.2) - Φ x with hR
  have mapsB : MapsTo (fun x : ℝ × ℝ => (x.1, H x.2)) B (Icc a (a + τ) ×ˢ Ioc 0 h1) :=
    fun x hx => ⟨hx.1, H0 _, Hy _ hx.2⟩
  have Rc : ContinuousOn R B :=
    (Pc.comp (continuous_fst.prodMk (Hc.comp continuous_snd)).continuousOn mapsB).sub
      Φc.continuousOn
  have Rn : ∀ x ∈ B, ∃ n : ℤ, R x = n * (2 * π) := by
    intro x hx
    refine turns (G x) _ _ (G0 _) ?_ (Φa _)
    exact Pa x.1 hx.1 (H x.2) ⟨H0 _, Hy _ hx.2⟩
  -- the parameter of `h`
  set y := Real.sqrt (δ / h - 1) with hy
  have hδh : 1 ≤ δ / h := (one_le_div hh.1).2 (hh.2.trans h1δ)
  have Hyh : H y = h := by
    show δ / (1 + y ^ 2) = h
    rw [hy, Real.sq_sqrt (by linarith), add_sub_cancel, div_div_cancel₀ δpos.ne']
  have yB : y0 ≤ y := by
    rw [hy0, hy]
    refine Real.sqrt_le_sqrt (sub_le_sub_right ?_ 1)
    exact div_le_div_of_nonneg_left δpos.le hh.1 hh.2
  have m1 : (a, y) ∈ B := ⟨⟨le_rfl, by linarith⟩, yB⟩
  have m2 : (a + τ, y) ∈ B := ⟨⟨by linarith, le_rfl⟩, yB⟩
  have := const B R Bc Rc Rn _ m2 _ m1
  simp only [hR, Hyh] at this
  have h2 := Dconst (a, y) (s0, 0)
  simp only [hD] at h2 Dθ
  linarith

/-! ### The two meetings -/

/-- A pass which runs on along the receiver from a meeting has height difference zero. -/
theorem zero_of_rule {A B : Passage} {k s t v : ℝ} {ς : ℝ → ℝ} (hA : A.localArc s)
    (hB : B.localArc t) (tv : t < v) (hv : Icc t v ⊆ B.I) (hς : ς t = s)
    (hu : Icc s (ς v) ⊆ A.I) (cA : ContinuousOn A.pos (Icc s (ς v)))
    (cB : ContinuousOn B.pos (Icc t v)) (fol : Fol B.pos A.pos t v ς) (h : A.rule B k s t)
    {e : Side} {d : ℝ} (hs : A.signed B k s t e d) : d = 0 := by
  have sv : s < ς v := by
    rw [← hς]; exact fol.mono ⟨le_rfl, tv.le⟩ ⟨tv.le, le_rfl⟩ tv
  obtain ⟨-, -, h3, h4, h5⟩ := h.2.1 e d hs
  rcases lt_trichotomy (e.sign * d) 0 with hn | h0 | hp
  · exfalso
    obtain ⟨-, f, hf, -, hsw⟩ := h3.1 hn
    obtain ⟨N, hN, -, him⟩ := hf.2.2
    have ct : Tendsto ς (𝓝[>] t) (𝓝 s) := by
      have h := (fol.cont t ⟨le_rfl, tv.le⟩).tendsto
      rw [hς] at h
      exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT tv))
    have : ∀ᶠ q in 𝓝[>] t, ¬0 < f.height e.opp B q := by
      filter_upwards [ct.eventually hN, Ioc_mem_nhdsGT tv] with q hq hq2
      have e1 : A.pos (ς q) = B.pos q := fol.pos q ⟨hq2.1.le, hq2.2⟩
      unfold Flattening.height
      rw [← e1, him _ hq]
      simp
    exact hsw (this.mono fun _ h => h)
  · have : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
    exact (mul_eq_zero.1 h0).resolve_left this
  · exfalso
    obtain ⟨-, N, hN, V, hV, hno⟩ := h5.1 hp
    refine hno s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV)
      ⟨ς v, hu ⟨sv.le, le_rfl⟩, v, hv ⟨tv.le, le_rfl⟩, sv, tv, ?_⟩
    have := arc_of_fol tv cB (by rw [hς]; exact cA) fol
    rw [hς] at this
    exact this.symm

/-- Increasing changes of time keep the right neighbourhoods. -/
theorem ev_right {ψ : ℝ → ℝ} (ψc : Continuous ψ) (ψm : StrictMono ψ) {x : ℝ} {P : ℝ → Prop}
    (h : ∀ᶠ r in 𝓝[>] x, P (ψ r)) : ∀ᶠ p in 𝓝[>] (ψ x), P p := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine mem_of_superset (Ioo_mem_nhdsGT (ψm hu)) fun p hp => ?_
  obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo (le_of_lt hu) ψc.continuousOn hp
  exact hsub hr

/-- **Two meetings one period apart are impossible** if the angle of the receiver has changed by a
non-zero number of turns. -/
theorem two_meets {A B : Passage} {k a t τ v η : ℝ} {c : ℝ → ℂ} {ψ σ : ℝ → ℝ} {T : ℤ}
    (per : Function.Periodic c τ) (τpos : 0 < τ) (ηpos : 0 < η) (ψc : Continuous ψ)
    (ψm : StrictMono ψ) (Ac : ∀ r ∈ Ioo (a - η) (a + τ + η), A.pos (ψ r) = c r)
    (A1 : A.localArc (ψ a)) (A2 : A.localArc (ψ (a + τ))) (Bl : B.localArc t) (Bp : B.pos t = c a)
    (tv : t < v) (σc : ContinuousOn σ (Icc t v)) (σm : StrictMonoOn σ (Icc t v)) (σt : σ t = a)
    (σp : ∀ q ∈ Icc t v, c (σ q) = B.pos q)
    (angle : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      A.arg (ψ (a + τ)) (ψ (a + τ + h)) = A.arg (ψ a) (ψ (a + h)) + 2 * π * T)
    (r1 : A.rule B k (ψ a) t) (r2 : A.rule B k (ψ (a + τ)) t) (hT : T ≠ 0)
    (hk : period k ≠ 0) : False := by
  -- both meetings have height difference zero
  have zero : ∀ x, x = a ∨ x = a + τ → A.localArc (ψ x) → A.rule B k (ψ x) t →
      ∀ e d, A.signed B k (ψ x) t e d → d = 0 := by
    intro x hx Ax rx e d hs
    have cx : ∀ r, c (r + (x - a)) = c r := by
      intro r
      rcases hx with rfl | rfl
      · rw [sub_self, add_zero]
      · rw [add_sub_cancel_left, per]
    have xa : a ≤ x ∧ x ≤ a + τ := by
      rcases hx with rfl | rfl
      exacts [⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩]
    obtain ⟨d1, hd1, hI1, hc1, ij1, lf1⟩ := Ax
    obtain ⟨d2, hd2, hI2, hc2, ij2, lf2⟩ := Bl
    set ς : ℝ → ℝ := fun q => ψ (σ q + (x - a)) with hς
    have ςt : ς t = ψ x := by simp only [hς, σt]; congr 1; ring
    -- shrink the time of `B`
    have ev1 : ∀ᶠ q in 𝓝[>] t, q ∈ Ioo t (min v (t + d2)) :=
      Ioo_mem_nhdsGT (lt_min tv (by linarith))
    have σlim : Tendsto σ (𝓝[>] t) (𝓝 a) := by
      have h := (σc t ⟨le_rfl, tv.le⟩).tendsto
      rw [σt] at h
      exact h.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT tv))
    have ψlim : Tendsto (fun r => ψ (r + (x - a))) (𝓝 a) (𝓝 (ψ x)) := by
      have h : Continuous fun r => ψ (r + (x - a)) := ψc.comp (continuous_id.add continuous_const)
      have e : ψ (a + (x - a)) = ψ x := by congr 1; ring
      exact e ▸ h.tendsto a
    have ev2 : ∀ᶠ q in 𝓝[>] t, ς q < ψ x + d1 :=
      (ψlim.comp σlim).eventually (Iio_mem_nhds (by linarith))
    have ev3 : ∀ᶠ q in 𝓝[>] t, σ q < a + η :=
      σlim.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨v', hv', hv2, hv3⟩ := (ev1.and (ev2.and ev3)).exists
    have tv' : t < v' := hv'.1
    have v'v : v' ≤ v := hv'.2.le.trans (min_le_left _ _)
    have v'd : v' ≤ t + d2 := hv'.2.le.trans (min_le_right _ _)
    have sub : Icc t v' ⊆ Icc t v := Icc_subset_Icc le_rfl v'v
    have fol : Fol B.pos A.pos t v' ς := by
      refine ⟨?_, ?_, fun q hq => ?_⟩
      · exact ψc.comp_continuousOn ((σc.mono sub).add continuousOn_const)
      · intro q hq q' hq' h
        exact ψm (by have := σm (sub hq) (sub hq') h; linarith)
      · have h1 : a ≤ σ q := by
          rw [← σt]; exact σm.monotoneOn ⟨le_rfl, tv.le⟩ (sub hq) hq.1
        have h2 : σ q < a + η :=
          (σm.monotoneOn (sub hq) (sub ⟨tv'.le, le_rfl⟩) hq.2).trans_lt hv3
        show A.pos (ψ (σ q + (x - a))) = B.pos q
        rw [Ac _ ⟨by linarith [xa.1], by linarith [xa.2]⟩, cx]
        exact σp q (sub hq)
    have i1 : Icc (ψ x) (ς v') ⊆ Icc (ψ x - d1) (ψ x + d1) :=
      Icc_subset_Icc (by linarith) hv2.le
    have i2 : Icc t v' ⊆ Icc (t - d2) (t + d2) := Icc_subset_Icc (by linarith) v'd
    exact zero_of_rule (A := A) (B := B) ⟨d1, hd1, hI1, hc1, ij1, lf1⟩ ⟨d2, hd2, hI2, hc2, ij2, lf2⟩
      tv' (i2.trans hI2) ςt (i1.trans hI1) (hc1.mono i1) (hc2.mono i2) fol rx hs
  obtain ⟨e, d, hs⟩ := r1.1
  have d0 := zero a (Or.inl rfl) A1 r1 e d hs
  obtain ⟨-, f, hf, hfs, m, n, ⟨bm, bn⟩, hd⟩ := hs
  have pos2 : A.pos (ψ (a + τ)) = A.pos (ψ a) := by
    rw [Ac _ ⟨by linarith, by linarith⟩, Ac _ ⟨by linarith, by linarith⟩, per]
  have posB : A.pos (ψ a) = B.pos t := by rw [Ac _ ⟨by linarith, by linarith⟩, Bp]
  -- the same flattening serves at the second meeting
  have st2 : f.straight A (ψ (a + τ)) := by
    obtain ⟨hp, h0, N, hN, hm, hi⟩ := hf
    refine ⟨hp, by rw [pos2]; exact h0, ?_⟩
    have : ψ ⁻¹' N ∈ 𝓝 a := ψc.continuousAt.preimage_mem_nhds hN
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 this
    set r' := min r η / 2 with hr'
    have r'0 : 0 < r' := by positivity
    have r'r : r' < r := by
      have := min_le_left r η; rw [hr']; linarith
    have r'η : r' < η := by
      have := min_le_right r η; rw [hr']; linarith
    have key : ∀ p ∈ Ioo (ψ (a + τ - r')) (ψ (a + τ + r')), ∃ h ∈ Ioo (a - r') (a + r'),
        p = ψ (h + τ) ∧ ψ h ∈ N ∧ A.pos p = A.pos (ψ h) := by
      intro p hp
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (by linarith) ψc.continuousOn hp
      have hh : y - τ ∈ Ioo (a - r') (a + r') := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      refine ⟨y - τ, hh, by rw [sub_add_cancel], ?_, ?_⟩
      · refine hsub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      · rw [Ac _ ⟨by linarith [hy.1], by linarith [hy.2]⟩,
          Ac _ ⟨by linarith [hh.1], by linarith [hh.2]⟩]
        exact (per.sub_eq y).symm
    refine ⟨Ioo (ψ (a + τ - r')) (ψ (a + τ + r')),
      Ioo_mem_nhds (ψm (by linarith)) (ψm (by linarith)), ?_, ?_⟩
    · intro p hp q hq hpq
      obtain ⟨h, -, ep, hN1, e1⟩ := key p hp
      obtain ⟨h', -, eq, hN2, e2⟩ := key q hq
      rw [ep, eq] at hpq
      have : h < h' := by have := ψm.lt_iff_lt.1 hpq; linarith
      show (f.F (A.pos p)).re < (f.F (A.pos q)).re
      rw [e1, e2]
      exact hm hN1 hN2 (ψm this)
    · intro p hp
      obtain ⟨h, -, -, hN1, e1⟩ := key p hp
      rw [e1]
      exact hi _ hN1
  have bm2 : ∀ᶠ u in 𝓝[>] (ψ (a + τ)), f.angle A (ψ (a + τ)) u = fullTurn * ((m + T : ℤ) : ℝ) := by
    have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), f.angle A (ψ a) (ψ (a + h)) = fullTurn * m := by
      have c1 : Tendsto (fun h => ψ (a + h)) (𝓝[>] 0) (𝓝[>] (ψ a)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous fun h => ψ (a + h) := ψc.comp (continuous_const.add continuous_id)
          have := h.tendsto 0
          rw [add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · exact mem_of_superset self_mem_nhdsWithin fun h (hh : 0 < h) => ψm (by linarith)
      exact c1.eventually bm
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        f.angle A (ψ (a + τ)) (ψ (a + τ + h)) = fullTurn * ((m + T : ℤ) : ℝ) := by
      filter_upwards [h1, angle, Ioo_mem_nhdsGT ηpos] with h e1 e2 hh
      have e3 : A.pos (ψ (a + τ + h)) = A.pos (ψ (a + h)) := by
        rw [Ac _ ⟨by linarith [hh.1], by linarith [hh.2]⟩,
          Ac _ ⟨by linarith [hh.1], by linarith [hh.2]⟩, add_right_comm, per]
      unfold Flattening.angle at e1 ⊢
      rw [e2, pos2, e3]
      have : fullTurn = 2 * π := rfl
      rw [this] at e1 ⊢
      push_cast
      linear_combination e1
    have h3 : ∀ᶠ r in 𝓝[>] (a + τ),
        f.angle A (ψ (a + τ)) (ψ r) = fullTurn * ((m + T : ℤ) : ℝ) := by
      have c2 : Tendsto (fun r => r - (a + τ)) (𝓝[>] (a + τ)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h : Continuous fun r : ℝ => r - (a + τ) := continuous_id.sub continuous_const
          have := h.tendsto (a + τ)
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · exact mem_of_superset self_mem_nhdsWithin fun r (hr : a + τ < r) => sub_pos.2 hr
      filter_upwards [c2.eventually h2] with r hr
      rwa [add_sub_cancel] at hr
    exact ev_right ψc ψm h3
  have s2 : A.signed B k (ψ (a + τ)) t e (d - T * period k) := by
    refine ⟨⟨A2, Bl, by rw [pos2, posB]⟩, f, st2, hfs, m + T, n, ⟨bm2, bn⟩, ?_⟩
    rw [hd]
    push_cast
    ring
  have := zero (a + τ) (Or.inr rfl) A2 r2 e _ s2
  rw [d0, zero_sub, neg_eq_zero, mul_eq_zero] at this
  rcases this with h | h
  exacts [hT (by exact_mod_cast h), hk h]

end IGBlueprint.Lib.PrintedEscape
