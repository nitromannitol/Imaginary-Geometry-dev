import IGBlueprint.Lib.RingStrandsHelpPath

/-!
# Crossings of a ring: a dyadic line follows the path to the exit

No probability. A path which is locally a segment of the lines is followed, up to the exit from a good disc, by the line
from one dyadic seed. In one disc all lines are those of one plane field, where a common directed arc gives a common
tail; so a second helper line takes over where the first one might stop.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.RingStrands

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin (Co Fol)

variable {σ : ℝ → ℂ} {τ : ℝ → ℝ} {a b : ℝ}

/-- **The helper line.** Where `σ` is a segment of the lines, the line from a dyadic seed of the open set `V` runs along
`σ` from a time `t₁` on, and has not left the disc before. -/
theorem helper_start {U : Window} {z : ℕ → ℂ} {X : ℕ → ℝ → ℂ} (hX : ∀ o s, GoodDisc U o s → DiscOK z X o s)
    (hz : dyadicSeeds U ⊆ range z) {o : ℂ} {r : ℝ} (hB : GoodDisc U o r) {L : ℂ → ℝ → ℂ}
    (hS : ∀ i, z i ∈ ball o (4 * r) → SameTo (X i) (L (z i)) (ball o (4 * r)))
    {o' : ℂ} {r' : ℝ} (hd : GoodDisc U o' r') {i : ℕ} (hi : z i ∈ ball o' (4 * r'))
    {T : ℝ} (hT : ExitAt (X i) (ball o' (4 * r')) T) (hf : Fol σ (X i) a b τ) (hτ : ∀ q ∈ Icc a b, τ q < T)
    {t₁ t₂ t₃ : ℝ} (ha2 : a ≤ t₂) (h21 : t₂ < t₁) (h13 : t₁ < t₃) (h3b : t₃ ≤ b)
    {V : Set ℂ} (hV : IsOpen V) (hVB : V ⊆ ball o (4 * r)) (h1V : σ t₁ ∈ V)
    (hσ : ∀ q ∈ Icc t₂ t₃, σ q ∈ ball o (4 * r)) :
    ∃ j, z j ∈ dyadicSeeds U ∧ z j ∈ V ∧ ∃ τ', Fol σ (L (z j)) t₁ t₃ τ' ∧ ∀ v ≤ τ' t₃, L (z j) v ∈ ball o (4 * r) := by
  obtain ⟨Ld, hLd, hSd⟩ := hX o' r' hd
  obtain ⟨Ti, Ti', hxi, -, e, he⟩ := hSd i hi
  obtain rfl : Ti = T := exit_eq hxi hT
  have h12 : t₂ ≤ t₃ := (h21.trans h13).le
  have m3 : t₃ ∈ Icc a b := ⟨ha2.trans h12, h3b⟩
  obtain ⟨κ, hκ, -, hκv⟩ := iso_lift e he (hf.mono' ha2 h3b) h12 (hτ t₃ m3).le
  have hd1 : ∀ u ≤ κ t₃, Ld (z i) u ∈ ball o' (4 * r') := fun u hu => by
    obtain ⟨v, hv, h⟩ := hκv u hu
    rw [h]
    exact hxi.2 v (hv.trans_lt (hτ t₃ m3))
  have n1 : t₁ ∈ Icc t₂ t₃ := ⟨h21.le, h13.le⟩
  have n2 : t₂ ∈ Icc t₂ t₃ := ⟨le_rfl, h12⟩
  have n3 : t₃ ∈ Icc t₂ t₃ := ⟨h12, le_rfl⟩
  have hc : Ld (z i) (κ t₁) = σ t₁ := hκ.pos t₁ n1
  have hk : κ t₂ < κ t₁ := hκ.mono n2 n1 h21
  have h1d : σ t₁ ∈ ball o' (4 * r') := hc ▸ hd1 _ (hκ.mono n1 n3 h13).le
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 (hV.inter isOpen_ball) (σ t₁) ⟨h1V, h1d⟩
  set ε := min (ε₁ / 2) (κ t₁ - κ t₂) with hεd
  have hε : 0 < ε := lt_min (half_pos hε₁) (sub_pos.2 hk)
  have hεball : closedBall (σ t₁) ε ⊆ V ∩ ball o' (4 * r') :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hε₁))).trans hball
  obtain ⟨l, p, hp, s, hs, t, hM, hnear⟩ := hLd.loc (z i) (mem_range_self i) (κ t₁) ε hε
  rw [hc] at hnear
  have hpb : p ∈ closedBall (σ t₁) ε :=
    isClosed_closedBall.mem_of_tendsto (hLd.tame.ridge l p hp).bot ((eventually_le_atBot t).mono hnear)
  have hpV : p ∈ V := (hεball hpb).1
  have hpd : p ∈ ball o' (4 * r') := (hεball hpb).2
  have hpU : p ∈ dyadicSeeds U := by
    refine ⟨?_, l, hp⟩
    have h0 := hB.2.2.1
    refine hB.2.2.2.2 (subset_closure ?_)
    show p ∈ interior (ball o (6 * r))
    rw [isOpen_ball.interior_eq]
    exact ball_subset_ball (by linarith) (hVB hpV)
  obtain ⟨j, rfl⟩ := hz hpU
  have hκ1 : Fol σ (Ld (z i)) t₁ t₃ κ := hκ.mono' h21.le le_rfl
  obtain ⟨μ, hμ, -, hμv⟩ := mat_fol hM hκ1 h13.le hs.2
  have hμ2 : ∀ v ≤ μ t₃, Ld (z j) v ∈ ball o' (4 * r') ∧ Ld (z j) v ∈ ball o (4 * r) := by
    intro v hv
    rcases le_or_gt v t with h | h
    · have h2 := hεball (hnear v h)
      exact ⟨h2.2, hVB h2.1⟩
    · obtain ⟨w, hw, hwv⟩ := hμv v ⟨h.le, hv⟩
      have h2 : κ t₂ ≤ s := by
        have := min_le_right (ε₁ / 2) (κ t₁ - κ t₂)
        linarith [hs.1]
      obtain ⟨q, hq, rfl⟩ := intermediate_value_Icc h12 hκ.cont ⟨h2.trans hw.1, hw.2⟩
      rw [hwv]
      refine ⟨hd1 _ hw.2, ?_⟩
      rw [hκ.pos q hq]
      exact hσ q hq
  obtain ⟨Tj, Tj', -, hyj, ej, hej⟩ := hSd j hpd
  have hμT : μ t₃ < Tj' := by
    by_contra h
    exact hyj.1 (hμ2 _ (not_lt.1 h)).1
  obtain ⟨ρ, hρ, -, hρv⟩ := iso_lift (x := Ld (z j)) (y := X j) ej.symm
    (fun q => by rw [← hej, ej.apply_symm_apply]) hμ h13.le hμT.le
  have hρ2 : ∀ u ≤ ρ t₃, X j u ∈ ball o (4 * r) := fun u hu => by
    obtain ⟨v, hv, h⟩ := hρv u hu
    rw [h]
    exact (hμ2 v hv).2
  obtain ⟨Sj, Sj', hxS, -, f, hff⟩ := hS j (hVB hpV)
  have hρS : ρ t₃ < Sj := by
    by_contra h
    exact hxS.1 (hρ2 _ (not_lt.1 h))
  obtain ⟨ν, hν, -, hνv⟩ := iso_lift f hff hρ h13.le hρS.le
  refine ⟨j, hpU, hpV, ν, hν, fun v hv => ?_⟩
  obtain ⟨u, hu, h⟩ := hνv v hv
  rw [h]
  exact hρ2 u hu

/-- **Piece 3.** -/
theorem helper_follows : HelperFollows := by
  intro U z X hX hz o r hB σ t e hte hσc hseg hσ0 hσB hσe
  obtain ⟨L, hL, hS⟩ := hX o r hB
  have hr : 0 < r := hB.2.2.1
  have hsub : ball o (2 * r) ⊆ ball o (4 * r) := ball_subset_ball (by linarith)
  obtain ⟨a, b, hat, htb, o', r', hd, i, hi, T, hT, τ, hf, hτ⟩ := hseg t ⟨le_rfl, hte⟩
  have h1 : ∀ᶠ q in 𝓝[Icc t e] t, σ q ∈ ball o (2 * r) :=
    (hσc t ⟨le_rfl, hte.le⟩).eventually_mem (isOpen_ball.mem_nhds hσ0)
  obtain ⟨η, hη, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set m := min (min (η / 2) (b - t)) ((e - t) / 2) with hmd
  have hm : 0 < m := lt_min (lt_min (half_pos hη) (sub_pos.2 htb)) (half_pos (sub_pos.2 hte))
  have m1 : m ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have m2 : m ≤ b - t := (min_le_left _ _).trans (min_le_right _ _)
  have m3 : m ≤ (e - t) / 2 := min_le_right _ _
  have hin : ∀ q ∈ Icc t (t + m), σ q ∈ ball o (2 * r) := fun q hq => by
    refine h2 ⟨?_, hq.1, by linarith [hq.2]⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hq.1])]
    linarith [hq.2]
  set t₁ := t + 2 * m / 3 with ht₁
  set t₂ := t + m / 3 with ht₂
  set t₃ := t + m with ht₃
  have h21 : t₂ < t₁ := by linarith
  have h13 : t₁ < t₃ := by linarith
  have ht1 : t < t₁ := by linarith
  have h1e : t₁ < e := by linarith
  obtain ⟨j, hj, hjV, μ, hμ, hμB⟩ := helper_start hX hz hB hS hd hi hT hf hτ (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)
    (by linarith) h21 h13 (by linarith) isOpen_ball hsub (hin t₁ ⟨ht1.le, h13.le⟩)
    (fun q hq => hsub (hin q ⟨by linarith [hq.1], hq.2⟩))
  obtain ⟨Tj, T', hxj, hyj, ee, hee⟩ := hS j (hsub hjV)
  have hR : Ridge (L (z j)) (z j) := hL.ridge _ (mem_range_self j)
  have hμT : μ t₃ < T' := by
    by_contra h
    exact hyj.1 (hμB _ (not_lt.1 h))
  let Good : ℝ → Prop := fun u => ∃ ν, Fol σ (L (z j)) t₁ u ν ∧ ν t₁ = μ t₁ ∧ ν u < T'
  have hdown : ∀ u v, Good v → t₁ ≤ u → u ≤ v → Good u := by
    rintro u v ⟨ν, hν, h0, hv⟩ hu huv
    exact ⟨ν, hν.mono' le_rfl huv, h0, (hν.mono.monotoneOn ⟨hu, huv⟩ ⟨hu.trans huv, le_rfl⟩ huv).trans_lt hv⟩
  have hall : ∀ u ∈ Ioo t₁ e, Good u := by
    intro u₀ hu₀
    by_contra hbad
    set G := {u | t₁ ≤ u ∧ Good u} with hGd
    have hG3 : t₃ ∈ G := ⟨h13.le, μ, hμ, rfl, hμT⟩
    have hbd : ∀ u ∈ G, u ≤ u₀ := fun u hu => by
      by_contra h
      exact hbad (hdown u₀ u hu.2 hu₀.1.le (not_le.1 h).le)
    set S := sSup G with hSd
    have h3S : t₃ ≤ S := le_csSup ⟨u₀, hbd⟩ hG3
    have hSe : S < e := (csSup_le ⟨_, hG3⟩ hbd).trans_lt hu₀.2
    have hS1 : t₁ < S := h13.trans_le h3S
    obtain ⟨a', b', haS, hSb, o'', r'', hd', i', hi', T'', hT'', τ'', hf', hτ''⟩ :=
      hseg S ⟨(ht1.trans hS1).le, hSe⟩
    set w := max a' t₁ with hw
    have hwS : w < S := max_lt haS hS1
    have hwa : a' ≤ w := le_max_left _ _
    have hw1 : t₁ ≤ w := le_max_right _ _
    set s₂ := w + (S - w) / 3 with hs₂
    set s₁ := w + 2 * (S - w) / 3 with hs₁
    set s₃ := S + (min b' e - S) / 2 with hs₃
    have hbe : S < min b' e := lt_min hSb hSe
    have k3 : S < s₃ := by linarith
    have k3b : s₃ ≤ b' := by linarith [min_le_left b' e]
    have k3e : s₃ < e := by linarith [min_le_right b' e]
    have k21 : s₂ < s₁ := by linarith
    have k1S : s₁ < S := by linarith
    have k11 : t₁ ≤ s₁ := by linarith
    have k13 : s₁ < s₃ := k1S.trans k3
    set u := (s₁ + S) / 2 with hu
    have k1u : s₁ < u := by linarith
    have kuS : u < S := by linarith
    have gu : Good u := by
      obtain ⟨v, hv, huv⟩ := exists_lt_of_lt_csSup ⟨_, hG3⟩ kuS
      exact hdown u v hv.2 (by linarith) huv.le
    obtain ⟨j', -, -, μ', hμ', -⟩ := helper_start hX hz hB hS hd' hi' hT'' hf' hτ'' (t₁ := s₁) (t₂ := s₂)
      (t₃ := s₃) (by linarith) k21 k13 k3b isOpen_ball Subset.rfl (hσB s₁ ⟨by linarith, by linarith⟩)
      (fun q hq => hσB q ⟨by linarith [hq.1], hq.2.trans_lt k3e⟩)
    obtain ⟨ν, hν, hν0, hνu⟩ := gu
    have c1 : Co σ (L (z j)) s₁ (ν s₁) := ⟨u, k1u, ν, rfl, hν.mono' k11 le_rfl⟩
    have c2 : Co σ (L (z j')) s₁ (μ' s₁) := ⟨u, k1u, μ', rfl, hμ'.mono' le_rfl (kuS.trans k3).le⟩
    have hmat := hL.arc _ (mem_range_self j) _ (mem_range_self j') _ _ (c1.symm.trans c2)
    obtain ⟨κ, hκ, hκ0, -⟩ := mat_fol hmat.symm hμ' k13.le le_rfl
    have hglue := Fol.glue (hν.mono' le_rfl k1u.le) hκ k11 k13.le (hκ0 rfl).symm
    have hκT : κ s₃ < T' := by
      by_contra h
      have h4 : κ s₁ ≤ T' := by
        rw [hκ0 rfl]
        exact ((hν.mono.monotoneOn ⟨k11, k1u.le⟩ ⟨k11.trans k1u.le, le_rfl⟩ k1u.le).trans_lt hνu).le
      obtain ⟨q, hq, hqT⟩ := intermediate_value_Icc k13.le hκ.cont ⟨h4, not_lt.1 h⟩
      apply hyj.1
      rw [← hqT, hκ.pos q hq]
      exact hσB q ⟨by linarith [hq.1], hq.2.trans_lt k3e⟩
    have g3 : Good s₃ := by
      refine ⟨_, hglue, ?_, ?_⟩
      · exact (ite_eq_left k11).trans hν0
      · exact (ite_eq_right (not_le.2 k13)).trans_lt hκT
    exact absurd (le_csSup ⟨u₀, hbd⟩ (show s₃ ∈ G from ⟨k11.trans k13.le, g3⟩)) (not_le.2 k3)
  obtain ⟨ν, hν, -, hνe⟩ := lift_to_end hR.cont hR.arc h1e (hσc.mono (Icc_subset_Icc ht1.le le_rfl)) hyj hσe hall
  obtain ⟨ρ, hρ, hρe, -⟩ := iso_lift (x := L (z j)) (y := X j) ee.symm
    (fun q => by rw [← hee, ee.apply_symm_apply]) hν h1e.le hνe.le
  refine ⟨j, hj, hjV, t₁, ⟨ht1, h1e⟩, ρ, hρ, ?_⟩
  rw [hρe hνe]
  exact hxj

end IGBlueprint.Lib.RingStrands
