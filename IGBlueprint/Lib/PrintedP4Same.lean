import IGBlueprint.Lib.N28_2ContactSplice
import IGBlueprint.Lib.N62_8FinDefs
import IGBlueprint.Lib.N62_8FinDetLft
import IGBlueprint.Lib.N62_8FinDetRdg

/-!
# Equal heights of two passages on a common arc

A boundary value of a field is unique.  So two passages which run along one arc and both have
the flow line heights of the field there have the same height on it.

The argument of a passage is only known to be continuous for nearby times, so the heights are
compared at pairs of nearby times.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N62_8Fin

/-- A continuous function with integer values is constant on a preconnected set. -/
private theorem eq_of_int_values {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S)
    {g : X → ℝ} (hg : ContinuousOn g S) (hint : ∀ z ∈ S, ∃ n : ℤ, g z = n) :
    ∀ z ∈ S, ∀ w ∈ S, g z = g w := by
  have key : ∀ z ∈ S, ∀ w ∈ S, ¬ g z < g w := by
    intro z hz w hw hlt
    obtain ⟨n, hn⟩ := hint z hz
    obtain ⟨m, hm⟩ := hint w hw
    have hnm : n + 1 ≤ m := by
      rw [hn, hm] at hlt
      have : n < m := by exact_mod_cast hlt
      omega
    have hnm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    obtain ⟨v, hv, hgv⟩ := hS.intermediate_value hz hw hg
      (show (n : ℝ) + 1 / 2 ∈ Icc (g z) (g w) from ⟨by rw [hn]; linarith, by rw [hm]; linarith⟩)
    obtain ⟨j, hj⟩ := hint v hv
    rw [hj] at hgv
    have h2 : 2 * j = 2 * n + 1 := by
      have : (2 : ℝ) * j = 2 * n + 1 := by linarith
      exact_mod_cast this
    omega
  intro z hz w hw
  exact le_antisymm (not_lt.1 (key w hw z hz)) (not_lt.1 (key z hz w hw))

/-- Two arguments of one vector differ by a multiple of `2 * π`. -/
private theorem argOf_diff {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) :
    ∃ n : ℤ, x - y = n * (2 * π) := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using hx.1
  have h : cis x = cis y := mul_left_cancel₀ hz (hx.2.symm.trans hy.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

private theorem sideChart_shrink {c : Passage} {σ : Side} {τ r r' : ℝ} {Φ : ℂ → ℂ} {L : ℂ → ℂ → ℝ}
    {α : ℂ → ℝ} {ρ : ℝ → ℝ} (h : SideChart c σ τ r Φ L α ρ) (h0 : 0 < r') (hle : r' ≤ r) :
    SideChart c σ τ r' Φ L α ρ := by
  have hb : base r' ⊆ base r := fun z hz => ⟨hz.1, hz.2.trans_le hle⟩
  have hd : halfDisk r' ⊆ halfDisk r := fun z hz => ⟨hz.1, ball_subset_ball hle hz.2⟩
  have hI : Ioo (-r') r' ⊆ Ioo (-r) r := Ioo_subset_Ioo (by linarith) hle
  refine ⟨h0, h.cont.mono hb, h.inj.mono hb, h.diff.mono hd, ?_, fun z hz => h.diag z (hd hz), h.at_,
    h.time.mono hI, h.mono.mono hI, fun x hx => h.mem x (hI hx)⟩
  exact ⟨h.pair.1.mono fun z hz => ⟨hb hz.1, hb hz.2.1, hz.2.2⟩, fun z hz w hw => h.pair.2 z (hb hz) w (hb hw)⟩

/-- Two passages with flow line heights at one corresponding time of a common arc have the same
height all along the arc. -/
theorem heights_of_two_banked (k : ℝ) (h : HField) (a b : Passage) (s u t w : ℝ) (σ : ℝ → ℝ)
    (pa : ∀ q ∈ Icc s u, a.localArc q) (pb : ∀ q ∈ Icc t w, b.localArc q)
    (hc : IGBlueprint.Lib.N27_3.Corr a b s u t w σ)
    (r : ℝ) (hr : r ∈ Ioo s u) (hH : a.pos r ∈ H) (hA : Banked k h a r) (hB : Banked k h b (σ r)) :
    ∃ d > 0, ∀ x ∈ Icc s u, ∀ y ∈ Icc s u, x < y → y < x + d →
      a.offset + chi k * a.arg x y = b.offset + chi k * b.arg (σ x) (σ y) := by
  have hsu : s < u := hr.1.trans hr.2
  have hrI : r ∈ Icc s u := Ioo_subset_Icc_self hr
  have hmaps : MapsTo σ (Icc s u) (Icc t w) := hc.maps hsu.le
  set D : ℝ → ℝ → ℝ := fun p q =>
    a.offset + chi k * a.arg p q - (b.offset + chi k * b.arg (σ p) (σ q)) with hD
  -- around each time the difference of the heights is constant
  have hwin : ∀ x ∈ Icc s u, ∃ e > 0, ∃ C : ℝ, ∀ p ∈ Icc s u, ∀ q ∈ Icc s u, p ∈ ball x e →
      q ∈ ball x e → p < q → D p q = C := by
    intro x hx
    obtain ⟨da, hda, -, -, hai, haL⟩ := pa x hx
    obtain ⟨db, hdb, -, -, -, hbL⟩ := pb (σ x) (hmaps hx)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.1 (hc.cont x hx) db hdb
    set e := min da δ with he
    have he0 : 0 < e := lt_min hda hδ
    refine ⟨e, he0, ?_⟩
    set J : Set ℝ := Icc s u ∩ ball x e with hJ
    set T : Set (ℝ × ℝ) := secantDomain J with hT
    have hTc : Convex ℝ T := by
      have hJc : Convex ℝ J := (convex_Icc s u).inter (convex_ball x e)
      have : T = (J ×ˢ J) ∩ {p : ℝ × ℝ | (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ) p < 0} := by
        ext p
        simp [hT, secantDomain, and_assoc]
      rw [this]
      exact (hJc.prod hJc).inter (convex_halfSpace_lt (LinearMap.isLinear _) 0)
    have haw : ∀ p ∈ J, p ∈ Icc (x - da) (x + da) := by
      intro p hp
      have := mem_ball.1 hp.2
      rw [Real.dist_eq, abs_lt] at this
      have h1 : e ≤ da := min_le_left _ _
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have hbw : ∀ p ∈ J, σ p ∈ Icc (σ x - db) (σ x + db) := by
      intro p hp
      have h1 := hcont hp.1 ((mem_ball.1 hp.2).trans_le (min_le_right _ _))
      rw [Real.dist_eq, abs_lt] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have haT : MapsTo (fun p : ℝ × ℝ => p) T (secantDomain (Icc (x - da) (x + da))) :=
      fun p hp => ⟨haw _ hp.1, haw _ hp.2.1, hp.2.2⟩
    have hbT : MapsTo (Prod.map σ σ) T (secantDomain (Icc (σ x - db) (σ x + db))) :=
      fun p hp => ⟨hbw _ hp.1, hbw _ hp.2.1, hc.mono hp.1.1 hp.2.1.1 hp.2.2⟩
    have hDc : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) T := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => a.arg p.1 p.2) T := haL.1.mono haT
      have hσ : ContinuousOn (Prod.map σ σ) T :=
        (hc.cont.prodMap hc.cont).mono fun p hp => ⟨hp.1.1, hp.2.1.1⟩
      have h2 : ContinuousOn (fun p : ℝ × ℝ => b.arg (σ p.1) (σ p.2)) T := hbL.1.comp hσ hbT
      exact (continuousOn_const.add (continuousOn_const.mul h1)).sub
        (continuousOn_const.add (continuousOn_const.mul h2))
    have hint : ∀ p ∈ T, ∃ n : ℤ, (D p.1 p.2 - (a.offset - b.offset)) / (chi k * (2 * π)) = n := by
      intro p hp
      have h1 := haL.2 p (haT hp)
      have h2 := hbL.2 _ (hbT hp)
      simp only [Prod.map_fst, Prod.map_snd] at h2
      rw [← hc.pos _ hp.1.1, ← hc.pos _ hp.2.1.1] at h2
      obtain ⟨n, hn⟩ := argOf_diff h1 h2
      by_cases h0 : chi k * (2 * π) = 0
      · exact ⟨0, by simp [h0]⟩
      refine ⟨n, ?_⟩
      rw [div_eq_iff h0]
      simp only [hD]
      linear_combination (chi k) * hn
    have hconst : ∀ p ∈ T, ∀ q ∈ T, D p.1 p.2 = D q.1 q.2 := by
      intro p hp q hq
      by_cases h0 : chi k * (2 * π) = 0
      · have hk0 : chi k = 0 := by
          rcases mul_eq_zero.1 h0 with h | h
          · exact h
          · exact absurd h (by positivity)
        simp [hD, hk0]
      have h1 := eq_of_int_values hTc.isPreconnected
        (g := fun p : ℝ × ℝ => (D p.1 p.2 - (a.offset - b.offset)) / (chi k * (2 * π)))
        ((hDc.sub continuousOn_const).div_const _) hint p hp q hq
      have := (div_left_inj' h0).1 h1
      linarith
    by_cases hne : T.Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      exact ⟨D p0.1 p0.2, fun p hp q hq hpe hqe hpq => hconst (p, q) ⟨⟨hp, hpe⟩, ⟨hq, hqe⟩, hpq⟩ p0 hp0⟩
    · exact ⟨0, fun p hp q hq hpe hqe hpq => absurd ⟨(p, q), ⟨hp, hpe⟩, ⟨hq, hqe⟩, hpq⟩ hne⟩
  choose! e he C hC using hwin
  -- every window has two different times
  have htwo : ∀ x ∈ Icc s u, ∀ d > 0, ∃ p ∈ Icc s u, ∃ q ∈ Icc s u, p ∈ ball x d ∧ q ∈ ball x d ∧ p < q := by
    intro x hx d hd
    have hlt : max s (x - d / 2) < min u (x + d / 2) :=
      max_lt (lt_min hsu (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
    have hin : ∀ y ∈ Icc (max s (x - d / 2)) (min u (x + d / 2)), y ∈ Icc s u ∧ y ∈ ball x d := by
      intro y hy
      have h1 := max_le_iff.1 hy.1
      have h2 := le_min_iff.1 hy.2
      refine ⟨⟨h1.1, h2.1⟩, ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [h1.2], by linarith [h2.2]⟩
    have h1 := hin _ (left_mem_Icc.2 hlt.le)
    have h2 := hin _ (right_mem_Icc.2 hlt.le)
    exact ⟨_, h1.1, _, h2.1, h1.2, h2.2, hlt⟩
  -- so the constant does not depend on the time
  have hloc : IsLocallyConstant (fun x : Icc s u => C x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, hx⟩
    have : ∀ᶠ y : Icc s u in 𝓝 ⟨x, hx⟩, (y : ℝ) ∈ ball x (e x) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds x (he x hx))
    filter_upwards [this] with y hy
    have hd : 0 < min (e y) (e x - dist (y : ℝ) x) := lt_min (he y y.2) (by have := mem_ball.1 hy; linarith)
    obtain ⟨p, hp, q, hq, hpb, hqb, hpq⟩ := htwo y y.2 _ hd
    have hsub : ball (y : ℝ) (min (e y) (e x - dist (y : ℝ) x)) ⊆ ball x (e x) :=
      ball_subset_ball' (by have := min_le_right (e y) (e x - dist (y : ℝ) x); linarith)
    show C y = C x
    rw [← hC y y.2 p hp q hq (ball_subset_ball (min_le_left _ _) hpb) (ball_subset_ball (min_le_left _ _) hqb) hpq,
      hC x hx p hp q hq (hsub hpb) (hsub hqb) hpq]
  have hCr : ∀ x ∈ Icc s u, C x = C r := by
    intro x hx
    have : PreconnectedSpace (Icc s u) := Subtype.preconnectedSpace isPreconnected_Icc
    exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨r, hrI⟩
  -- at the banked time the constant is zero
  have hzero : C r = 0 := by
    have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
    have hpts : points hWin = H := rfl
    have hN : Ioo s u ∩ ball r (e r) ∈ 𝓝 r :=
      inter_mem (Ioo_mem_nhds hr.1 hr.2) (ball_mem_nhds r (he r hrI))
    obtain ⟨r0, Φ, L, α, ρ, ch, hlift, hΦH, hρN⟩ := exists_left (pa r hrI) (hHo.mem_nhds hH) hN
    have hρI : ∀ x ∈ Ioo (-r0) r0, ρ x ∈ Icc s u := fun x hx => Ioo_subset_Icc_self (hρN hx).1
    have chb : SideChart b .left (σ r) r0 Φ L α (σ ∘ ρ) := by
      refine ⟨ch.pos, ch.cont, ch.inj, ch.diff, ch.pair, ch.diag, by simp [ch.at_],
        hc.cont.comp ch.time hρI, ?_, fun x hx => ⟨?_, ?_⟩⟩
      · intro x hx y hy hxy
        have h1 := ch.mono hx hy hxy
        simp only [Side.opp, Side.sign, one_mul, Function.comp_apply] at h1 ⊢
        exact hc.mono (hρI x hx) (hρI y hy) h1
      · obtain ⟨d, hd, hI, -⟩ := pb _ (hmaps (hρI x hx))
        exact hI ⟨by simp only [Function.comp_apply]; linarith, by simp only [Function.comp_apply]; linarith⟩
      · exact (ch.mem x hx).2.trans (hc.pos _ (hρI x hx))
    have hhb : halfDisk r0 ⊆ base r0 := fun z hz =>
      ⟨le_of_lt (show (0 : ℝ) < z.im from hz.1), mem_ball_zero_iff.1 hz.2⟩
    have hmap : MapsTo Φ (halfDisk r0) (points hWin) := by
      rw [hpts]; exact hΦH.mono_left hhb
    obtain ⟨r1, hr1, hv1⟩ := hA .left r0 Φ L α ρ ch hmap
    have hd1 : halfDisk r1 ⊆ halfDisk r0 := fun z hz => ⟨hz.1, ball_subset_ball hr1.2 hz.2⟩
    obtain ⟨r2, hr2, hv2⟩ := hB .left r1 Φ L α (σ ∘ ρ) (sideChart_shrink chb hr1.1 hr1.2) (hmap.mono_left hd1)
    set x0 := -(r2 / 2) with hx0
    set y0 := r2 / 2 with hy0
    have h20 := hr2.1
    have hx2 : x0 ∈ Ioo (-r2) r2 := ⟨by rw [hx0]; linarith, by rw [hx0]; linarith⟩
    have hy2 : y0 ∈ Ioo (-r2) r2 := ⟨by rw [hy0]; linarith, by rw [hy0]; linarith⟩
    have hxy : x0 < y0 := by rw [hx0, hy0]; linarith
    have h21 : Ioo (-r2) r2 ⊆ Ioo (-r1) r1 := Ioo_subset_Ioo (by linarith [hr2.2]) hr2.2
    have h10 : Ioo (-r1) r1 ⊆ Ioo (-r0) r0 := Ioo_subset_Ioo (by linarith [hr1.2]) hr1.2
    have hvA := bv_shrink (U := hWin) (h := h) (T := Φ) (a := α) (σ := chi k) (r := r1) (m := r2) hr2.2
      (ch.diff.mono hd1) (ch.inj.mono (hd1.trans hhb)) (hmap.mono_left hd1) (hlift.1.mono hd1)
      (hv1 x0 (h21 hx2) y0 (h21 hy2) hxy)
    have hvB := hv2 x0 hx2 y0 hy2 hxy
    have huniq := IGBlueprint.Lib.N59_2Fin.boundaryValue_unique isOpen_Ioo
      (nonempty_Ioo.2 (by linarith : -r2 < r2)) hvA hvB
    have hx00 : x0 ∈ Ioo (-r0) r0 := h10 (h21 hx2)
    have hy00 : y0 ∈ Ioo (-r0) r0 := h10 (h21 hy2)
    have hρ : ρ x0 < ρ y0 := by
      have h1 := ch.mono hx00 hy00 hxy
      simpa only [Side.opp, Side.sign, one_mul] using h1
    have hσρ : σ (ρ x0) < σ (ρ y0) := hc.mono (hρI _ hx00) (hρI _ hy00) hρ
    simp only [bankHeight, Function.comp_apply, min_eq_left hρ.le, max_eq_right hρ.le,
      min_eq_left hσρ.le, max_eq_right hσρ.le] at huniq
    have h0 : D (ρ x0) (ρ y0) = 0 := by
      simp only [hD]
      linear_combination huniq
    rw [← h0]
    exact (hC r hrI _ (hρI _ hx00) _ (hρI _ hy00) (hρN hx00).2 (hρN hy00).2 hρ).symm
  -- conclusion
  obtain ⟨d, hd, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := s) (b := u))
    (c := fun i : Icc s u => ball (i : ℝ) (e i)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (he x hx)⟩)
  refine ⟨d, hd, fun x hx y hy hxy hyd => ?_⟩
  obtain ⟨i, hi⟩ := hleb x hx
  have hyb : y ∈ ball x d := by
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have h1 := hC i i.2 x hx y hy (hi (mem_ball_self hd)) (hi hyb) hxy
  rw [hCr i i.2, hzero] at h1
  exact sub_eq_zero.1 h1

end IGBlueprint.PrintedIV
