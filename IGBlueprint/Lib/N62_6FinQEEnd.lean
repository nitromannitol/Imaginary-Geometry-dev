import IGBlueprint.Lib.N62_6FinQEIdx
import IGBlueprint.Lib.N62_6FinQKEnd

/-!
# Node 62.6, east: `EastStepX`

`eastStepX_of`: the departure to the east from `CornerStep`. `eastStepX`: with the proof of `CornerStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_6Fin

open IGBlueprint IGBlueprint.Lib

/-- **The departure to the east**, from the step at the corner of a pocket. -/
theorem eastStepX_of {k : ℝ} (hk : k ∈ Ioo (2:ℝ) 4) (hC : CornerStep k) : EastStepX k := by
  intro Ω _ P d z θ b h B a hP hd hz hh hb hB
  have hfl : flowing k := ⟨by linarith [hk.1], hk.2⟩
  have hla := N9_5Fin.lam_pos hfl.1
  have hchi : chi k ≠ 0 := (N65_1Fin.chi_pos hfl).ne'
  have hav : avoid k ≤ 0 := by unfold avoid; linarith [hk.2]
  obtain ⟨G, ρ, p, x, t, Z, hR⟩ := exists_read (θ := θ) hk hd hz
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_chart
  obtain ⟨U, u1, u2, u3⟩ := N65_1Fin.exists_mark hfl
  have hU : Marked k U := ⟨u1, u2, u3⟩
  obtain ⟨d₀, hd₀⟩ := N28_2Fin.exists_dense_seeds hWin ⟨Complex.I, by show 0 < Complex.I.im; simp⟩
  -- all indices
  have main : ∀ᵐ h ∂d.law, ∀ (i : Idx) (q : ℚ), EaNum k (eaPhi k θ b i.1) (wallH k θ i.1 .right) (d.value i.2.1) → (q:ℝ) < i.2.2.1 → (0:ℝ) < i.2.2.1 →
      Disjoint (ball (i.2.1:ℝ) i.2.2.1) (d.changes : Set ℝ) → h ∈ Gam d Φ G ρ p x .right i → ∃ T g, EaH k (eaPhi k θ b i.1) (d.value i.2.1) d (ball ((i.2.1:ℝ):ℂ) ((q + i.2.2.1)/2)) T U d₀
        (ball (i.2.1:ℝ) i.2.2.1) h ∧ EaJ k θ (eaPhi k θ b i.1) (wallH k θ i.1 .right) (d.value i.2.1) (i.2.2.2/2) i.2.1 q T Φ ρ p x t Z U h g := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun q => ?_
    by_cases hn : EaNum k (eaPhi k θ b i.1) (wallH k θ i.1 .right) (d.value i.2.1) ∧ (q:ℝ) < i.2.2.1 ∧ (0:ℝ) < i.2.2.1 ∧ Disjoint (ball (i.2.1:ℝ) i.2.2.1) (d.changes : Set ℝ)
    swap
    · exact Eventually.of_forall fun h h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hn
    obtain ⟨n1, n2, n3, n4⟩ := hn
    have hBJ : ∀ w ∈ ball ((i.2.1:ℝ):ℂ) (((q:ℝ) + i.2.2.1)/2), w.im = 0 → w.re ∈ ball (i.2.1:ℝ) (i.2.2.1:ℝ) := fun w hw _ => by
      rw [mem_ball_iff_norm] at hw
      have h2 := (w - ((i.2.1:ℝ):ℂ)).abs_re_le_norm
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      rw [mem_ball, Real.dist_eq]; linarith
    obtain ⟨T, hT, hH⟩ := ae_eaH hfl hC hd hU hd₀ n1 (m := i.2.1) (q := ((q:ℝ) + i.2.2.1)/2) (s := i.2.2.1) (by linarith) n3
      fun y hy => ⟨N43_2Fin.value_const hd n4 hy, disjoint_left.1 n4 hy⟩
    filter_upwards [hH, ea_kernel hfl hR hd hΦm hΦ hU hd₀ i n1 hT (m := i.2.1) (q := q) (q' := ((q:ℝ) + i.2.2.1)/2) (by linarith) hBJ (hH.mono fun h h1 => h1.host)]
      with h h1 h2 _ _ _ _ hG
    obtain ⟨g, hg⟩ := h2 hG
    exact ⟨T, g, h1, hg⟩
  have back : ∀ {Q : HField → Prop}, (∀ᵐ h ∂d.law, Q h) → ∀ᵐ x ∂P, Q (h x) := fun hQ => ae_of_ae_map hh.1 (by rw [hh.2]; exact hQ)
  filter_upwards [back main, back hR.full, held_mark hfl hB hU.1] with ω hmain hfull hmark f1 f2 f3 _ _ r E hE hp v τ Pa
  have hG : h ω ∈ G := hfull f1
  have hxx : (⟨k,θ,d,z,h ω⟩ : Arrival).x = x (ρ (h ω)) := hR.land _ hG
  obtain ⟨R, hR0, hvR, hdis, hnear⟩ := Pa.near
  have hlt := Pa.lt
  simp only [a, hxx] at hvR hdis hnear hlt
  obtain ⟨i, q, hloc, hq, hM, s1, s2⟩ := exists_index hR hΦ hG hR0 hdis
  have hidx : (⟨k,θ,d,z,h ω⟩ : Arrival).index = i.1 := (congrArg (fun r : Rec => r.2.1) (hR.record _ hG)).trans hloc.idx
  have hval : d.value (⟨k,θ,d,z,h ω⟩ : Arrival).x = d.value i.2.1 := by rw [hxx]; exact N43_2Fin.value_const hd hloc.flat hloc.land
  obtain ⟨e1, e2⟩ := ea_heights (b := b) hfl.1 hchi hidx hval
  have hlow : low ⟨k,θ,d,z,h ω⟩ b < avoid k := low_lt (a := ⟨k,θ,d,z,h ω⟩) hfl f2 hb
  have hf3 : -2 < low ⟨k,θ,d,z,h ω⟩ b := f3
  have hn : EaNum k (eaPhi k θ b i.1) (wallH k θ i.1 .right) (d.value i.2.1) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, abs_lt]; constructor <;> nlinarith
    · rw [e1]; exact mul_lt_mul_of_pos_left (by linarith) hla
    · rw [e2]; nlinarith
  obtain ⟨T, g, Ha, Hj⟩ := hmain i q hn hq (dist_nonneg.trans_lt hloc.land) hloc.flat ⟨hG, hloc⟩
  have hvJ : (v:ℝ) ∈ ball (i.2.1:ℝ) (i.2.2.1:ℝ) := s1 (by rw [mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith)
  exact ea_conclude hchi hR hΦ hG hloc hU Ha Hj hM Pa hvJ (fun s hs => by
    obtain ⟨w, hw, h1⟩ := hnear s hs
    exact ⟨w, ball_subset_ball (by linarith) (s2 hw), h1⟩) hmark hE hp

/-- **The departure to the east.** -/
theorem eastStepX {k : ℝ} (hk : k ∈ Ioo (2:ℝ) 4) : EastStepX k := eastStepX_of hk (cornerStep ⟨by linarith [hk.1], hk.2⟩)

end IGBlueprint.Lib.N62_6Fin
