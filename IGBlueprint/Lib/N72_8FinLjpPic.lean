import IGBlueprint.Lib.N72_8FinWid

/-!
# Node 72.8, `CutPick`: the charts of the late walks are in a countable set

The charts of the walks of 72.5 are `fc (el e l n) d.x`; `e`, `l`, `n` are in countable sets, and the candidates `d` of a word are in a countable list, which is chosen without the
tests (`Tips`, `exists_tips`). `pic_list`: so the charts are in one countable set `F`, for all full families of tests. Most proofs are adapted copies, with the list visible.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ljp

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest IGBlueprint.Lib.N72_5Fin
open IGBlueprint.Lib.N47_2Fin (Whole Seen exists_seen)
open IGBlueprint.Lib.N72_2Fin.Ch (branch_eq)

/-- A countable list of candidates whose tips are dense on the chord. -/
def Tips (K : ℝ) (v : Word) (B : Set Candidate) : Prop := B.Countable ∧ (∀ d ∈ B, d.e = pole ∧ d.valid K v) ∧
  ∀ᵐ g ∂v.field K, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d ∈ B, d.available K v g ∧
    ((N47_2Fin.targetBranch K v pole g).map (roundIn Complex.I)).firstTime {d.tip K v Complex.I g} ∈ Ioo a b

theorem exists_tips (h42 : N72_2Fin.Open42_2L) : ∃ B : ℝ → Word → Set Candidate, ∀ K v, 4 < K → v.legal → Tips K v (B K v) := by
  have h : ∀ (K : ℝ) (v : Word), ∃ B : Set Candidate, 4 < K → v.legal → Tips K v B := fun K v => by
    by_cases hK : 4 < K ∧ v.legal
    · obtain ⟨B, hB⟩ := N72_2Fin.Ch.tipStep h42 K v Complex.I pole hK.1 hK.2 N72_2Fin.I_mem rfl (OnePoint.infty_ne_coe _)
      exact ⟨B, fun _ _ => hB⟩
    · exact ⟨∅, fun h1 h2 => (hK ⟨h1, h2⟩).elim⟩
  choose B hB using h
  exact ⟨B, hB⟩

section Chord

variable {K : ℝ} {v : Word} {S : WalkTests}

/-- **Listed candidates with these facts are dense on the chord.** (ADAPTED COPY of `N72_5Fin.chord_ae`, with the list visible.) -/
theorem chord_v (h42 : N72_2Fin.Open42_2L) (hK : 4 < K) (hv : v.legal) (hS : Full (dual K) S) {B : Set Candidate} (hT : Tips K v B) :
    ∀ᵐ g ∂v.field K, (graphPath K v g).start = pt 0 ∧ (graphPath K v g).trace ⊆ closure half ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      ∃ d ∈ B, Chd K S v g d ∧ (graphPath K v g).firstTime {tp d K v g} ∈ Ioo a b := by
  have hK0 : 0 < K := by linarith
  obtain ⟨hBc, hB, hBd⟩ := hT
  have e1 : ∀ᵐ g ∂v.field K, ∀ d ∈ B, d.available K v g → Chd K S v g d :=
    (ae_ball_iff hBc).2 fun d hd => chd_ae h42 hK ⟨hv, (hB d hd).1⟩ (hB d hd).2 hS
  filter_upwards [N49_3Fin.graph_side hK0 hv, hBd, e1] with g ⟨g2, _, g3⟩ g4 g5
  refine ⟨g2, g3, fun a b ha hab hb => ?_⟩
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round (graphPath K v g)
  have haI : a ∈ unitInterval := ⟨ha, hab.le.trans hb⟩
  have hbI : b ∈ unitInterval := ⟨ha.trans hab.le, hb⟩
  obtain ⟨d, hd, hav, hft⟩ := g4 (α a) (α b) (hα.mem haI).1 (hα.mono haI hbI hab) (hα.mem hbI).2
  have hc := g5 d hd hav
  rw [branch_eq rfl, N72_2Fin.map_round g3, hc.tip_eq] at hft
  have ht := hc.tp_on g3
  rw [hα.first ht] at hft
  have hτ := N4_1.firstTime_mem (graphPath K v g) {tp d K v g}
  exact ⟨d, hd, hc, (hα.mono.lt_iff_lt haI hτ).1 hft.1, (hα.mono.lt_iff_lt hτ hbI).1 hft.2⟩

end Chord

variable {p : ConeProfile} {x : DiskPair} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ}

/-- The facts at one slit domain. (ADAPTED COPY of `N72_5Fin.Pre`: the candidates are listed.) -/
def PreV (B : Set Candidate) (p : ConeProfile) (S : WalkTests) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (a b : ℂ → ℝ) (h : Frm p e l M c n) (x : DiskPair) : Prop :=
  ((frm p e h.tie.geo).path p.K x.2).trace ⊆ closure half ∧ ∃ g, ((graphPath p.K (vw p e l M c n) g).start = pt 0 ∧ (graphPath p.K (vw p e l M c n) g).trace ⊆ closure half ∧ ∀ r s : ℝ, 0 ≤ r → r < s → s ≤ 1 →
      ∃ d ∈ B, Chd p.K S (vw p e l M c n) g d ∧
        (graphPath p.K (vw p e l M c n) g).firstTime {tp d p.K (vw p e l M c n) g} ∈ Ioo r s) ∧
    (lau (op p e l M c).word (Qm (ze e) l n) a).localField (nn n) p.K (XF h.tie.geo p.K (-p.b) p.C x.2) =
      (lau (vw p e l M c n) sE b).localField (nn n) p.K g ∧
    ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (rn n), ((frm p e h.tie.geo).path p.K x.2).run t = pt (Qm (ze e) l n z)) →
      ((((frm p e h.tie.geo).path p.K x.2).part 0 T).map fun y =>
        pt (sE (Function.invFunOn (Qm (ze e) l n) (ball 0 1) (value y)))).Prefix (graphPath p.K (vw p e l M c n) g)

/-- ADAPTED COPY of `N72_5Fin.pre_ae`. -/
theorem pre_v (h42 : N72_2Fin.Open42_2L) (hK : 4 < p.K) {S : WalkTests} (hS : Full (dual p.K) S) (h : Frm p e l M c n) {B : Set Candidate} (hT : Tips p.K (vw p e l M c n) B) {a b : ℂ → ℝ}
    (la : Lift (ball 0 1) (Qm (ze e) l n) a) (la0 : ∀ y : ℝ, |y| < 1 → a y = 0) (lb : Lift (ball 0 1) sE b) (lb0 : ∀ y : ℝ, |y| < 1 → b y = 0) :
    ∀ᵐ x ∂markedLaw p, PreV B p S e l M c n a b h x := by
  have hK0 : 0 < p.K := by linarith
  have hw := tie_legal h.good h.low h.tie
  have hQ1 : Sym 1 (Qm (ze e) l n) := h.sym.mono one_pos (one_lt_rn n).le
  have h0 := (rn_mem n).1
  have h1 := (rn_mem n).2
  have hR : (rn n + 2) / 3 < 1 := by linarith
  have hm : (lau (op p e l M c).word (Qm (ze e) l n) a).matchesOn (nn n) p.K (lau (vw p e l M c n) sE b) := by
    refine lau_matches hR la la0 lb lb0 p.K fun x hx => ?_
    have hx1 : x ∈ Ioo (-1 : ℝ) 1 := abs_lt.1 (hx.trans hR)
    rw [sE_real]
    exact ⟨(cut_marks (one_lt_rn n) h.sym hw.1 hx1).symm, fun hn => cut_heights (one_lt_rn n) h.sym hw.1 p.K hx1 hn⟩
  have ht := transfer hK0 (N5_2.ready_of_legal hw) (N5_2.ready_of_legal h.legal) hQ1 sym_sE h0 (by linarith : rn n < (2 * rn n + 1) / 3)
    (by linarith : (2 * rn n + 1) / 3 < (rn n + 2) / 3) hR la lb hm (chord_v h42 hK h.legal hS hT)
    (G := fun y => pt (sE (Function.invFunOn (Qm (ze e) l n) (ball 0 1) (value y)))) fun z hz => by
      show pt (sE (Function.invFunOn (Qm (ze e) l n) (ball 0 1) (Qm (ze e) l n z))) = _
      rw [hQ1.inj.leftInvOn_invFunOn (cdisk_sub_ball h1 hz)]
  have hF := (frm_good h.good h.low h.tie)
  have h2 := N72_2Fin.Ch.graphs_eq hK0 hw.1
  have h3 := ae_of_ae_map hF.meas (hF.law.ae_le ((ht.and h2).and (N49_3Fin.graph_side hK0 hw)))
  filter_upwards [h3] with x hx
  obtain ⟨⟨⟨g, g1, g2, g3⟩, e1⟩, -, -, e3⟩ := hx
  have e2 : (frm p e h.tie.geo).path p.K x.2 = graphPath p.K (op p e l M c).word ((frm p e h.tie.geo).field x.2) := e1
  refine ⟨by rw [e2]; exact e3, g, g1, g2, ?_⟩
  rw [e2]
  exact g3

/-- ADAPTED COPY of `N72_5Fin.pic_of`. -/
theorem pic_v (hr : Whole x.1) {S : WalkTests} {s t : ℝ≥0} (hst : s < t) (h : Frm p e l M c n) {B : Set Candidate} {a b : ℂ → ℝ}
    (la : Lift (ball 0 1) (Qm (ze e) l n) a) (la0 : ∀ y : ℝ, |y| < 1 → a y = 0) (lb : Lift (ball 0 1) sE b) (lb0 : ∀ y : ℝ, |y| < 1 → b y = 0)
    (hP : PreV B p S e l M c n a b h x) (hne : ∀ s ≤ t, x.1.tip s ≠ (op p e l M c).poleImage)
    (hin : ∀ s ≤ t, ∃ ζ ∈ ball (0 : ℂ) (rn n), Qm (ze e) l n ζ = (op p e l M c).inv (x.1.tip s))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ha : x.1.arc t = (((frm p e h.tie.geo).path p.K x.2).part 0 τ).map (chS (op p e l M c))) :
    ∃ v ∈ Ioo s t, ∃ g, ∃ d ∈ B, ∃ σ, Pic p S x v e l M c n a b g d σ := by
  obtain ⟨hX, g, ⟨g1, g2, g3⟩, g4, g5⟩ := hP
  set X := (frm p e h.tie.geo).path p.K x.2 with hXd
  set Y := graphPath p.K (vw p e l M c n) g with hYd
  set Q := Qm (ze e) l n with hQd
  set o := op p e l M c with hod
  have hz : 0 < o.z.im := h.pw.z_pos
  have hQ1 : Sym 1 Q := h.sym.mono one_pos (one_lt_rn n).le
  have hn := rn_mem n
  have hrb : ball (0 : ℂ) (rn n) ⊆ ball 0 1 := ball_subset_ball hn.2.le
  have hsX := N72_2Fin.part_trace hX hτ
  -- the points of the chord in the first word
  have hXr' : ∀ y ∈ (X.part 0 τ).trace, ∃ ζ ∈ cdisk 1, ‖ζ‖ < rn n ∧ y = pt (Q ζ) := fun y hy => by
    have hm := hsX hy
    have h1 : chS o y ∈ (x.1.arc t).trace := by
      obtain ⟨α, hα⟩ := exists_seen ((chS_cont hz).mono hsX) ((chS_inj hz).mono hsX)
      rw [ha, hα.trace]; exact mem_image_of_mem _ hy
    rw [hr.arc_trace] at h1
    obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := h1
    rcases N5_3Fin.closed_half_cases hm with h2 | ⟨w, hw, h2⟩
    · rw [h2, chS_pole] at hq'
      exact absurd (OnePoint.coe_injective hq') (hne q hq.2)
    · rw [h2, chS_pt] at hq'
      obtain ⟨ζ, hζ, h3⟩ := hin q hq.2
      have h4 : Q ζ = w := by rw [h3, OnePoint.coe_injective hq', N24_1Fin.inv_f hz hw]
      have hζn := mem_ball_zero_iff.1 hζ
      refine ⟨ζ, ⟨h.up_of (mem_ball_zero_iff.2 (hζn.trans (hn.2.trans (one_lt_rn n)))) (by rw [← hQd, h4]; exact hw), (hζn.trans hn.2).le⟩, hζn, by rw [h2, h4]⟩
  have hXr : ∀ u ∈ Icc 0 τ, ∃ ζ ∈ ball (0 : ℂ) (rn n), X.run u = pt (Q ζ) := fun u hu => by
    obtain ⟨ζ, -, h2, h3⟩ := hXr' (X.run u) (by rw [N15_1.trace_part X le_rfl hτ.1 hτ.2]; exact mem_image_of_mem _ hu)
    exact ⟨ζ, mem_ball_zero_iff.2 h2, h3⟩
  obtain ⟨σ₁, hσ₁, hpre⟩ := g5 τ hτ hXr
  set G : SphereMap := fun y => pt (sE (Function.invFunOn Q (ball 0 1) (value y))) with hG
  have hGv : ∀ ζ ∈ cdisk 1, ‖ζ‖ < 1 → G (pt (Q ζ)) = pt (sE ζ) := fun ζ _ h1 => by
    show pt (sE (Function.invFunOn Q (ball 0 1) (Q ζ))) = _
    rw [hQ1.inj.leftInvOn_invFunOn (mem_ball_zero_iff.2 h1)]
  set F := mp p e l M c n with hF
  -- the two maps on a compact set
  have hKc : IsCompact (cdisk (rn n)) := isCompact_cdisk _
  have hKb : cdisk (rn n) ⊆ ball 0 1 := cdisk_sub_ball hn.2
  have hK1 : cdisk (rn n) ⊆ cdisk 1 := fun ζ hζ => ⟨hζ.1, hζ.2.trans hn.2.le⟩
  have hφ : ContinuousOn (fun ζ => pt (Q ζ)) (cdisk (rn n)) := OnePoint.continuous_coe.comp_continuousOn (hQ1.diff.continuousOn.mono hKb)
  set K₀ : Set Sph := (fun ζ => pt (Q ζ)) '' cdisk (rn n) with hK₀
  have hK₀c : IsCompact K₀ := hKc.image_of_continuousOn hφ
  have hsub : (X.part 0 τ).trace ⊆ K₀ := fun y hy => by
    obtain ⟨ζ, h1, h2, h3⟩ := hXr' y hy
    exact ⟨ζ, ⟨h1.1, h2.le⟩, h3.symm⟩
  have hGc : ContinuousOn G K₀ := by
    have h1 : ContinuousOn (fun y => Function.invFunOn Q (ball 0 1) (value y)) K₀ := by
      have hi : ∀ ζ ∈ cdisk (rn n), Function.invFunOn Q (ball 0 1) (value (pt (Q ζ))) = ζ := fun ζ hζ => hQ1.inj.leftInvOn_invFunOn (hKb hζ)
      refine N9_4Fin.inv_cont hKc hφ ?_ ?_ hi
      · rintro _ ⟨ζ, hζ, rfl⟩; show Function.invFunOn Q (ball 0 1) (value (pt (Q ζ))) ∈ _; rw [hi ζ hζ]; exact hζ
      · rintro _ ⟨ζ, hζ, rfl⟩; show pt (Q (Function.invFunOn Q (ball 0 1) (value (pt (Q ζ))))) = _; rw [hi ζ hζ]
    refine OnePoint.continuous_coe.comp_continuousOn (sym_sE.diff.continuousOn.comp h1 ?_)
    rintro _ ⟨ζ, hζ, rfl⟩
    show Function.invFunOn Q (ball 0 1) (Q ζ) ∈ _
    rw [hQ1.inj.leftInvOn_invFunOn (hKb hζ)]; exact hKb hζ
  have hGm : MapsTo G K₀ (closure half) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    show G (pt (Q ζ)) ∈ _
    rw [hGv ζ (hK1 hζ) (mem_ball_zero_iff.1 (hKb hζ))]
    have h1 := kE_maps (hK1 hζ)
    unfold kE at h1
    rwa [ite_eq_right (fun h3 => by have := mem_ball_zero_iff.1 (hKb hζ); rw [h3] at this; simp at this)] at h1
  have hYt : ((X.part 0 τ).map G).map F = x.1.arc t := by
    rw [N17_2Chart.map_map hK₀c isClosed_closure.isCompact hsub hGc hGm (mp_cont h), ha]
    refine N17_2Chart.map_congr hsub ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have h2 := mem_ball_zero_iff.1 (hKb hζ)
    show F (G (pt (Q ζ))) = _
    rw [hGv ζ (hK1 hζ) h2]
    show pt (o.f (Q (mE (pt (sE ζ))))) = _
    rw [mE_sE (hK1 hζ) h2]; rfl
  rw [← hpre] at hYt
  have hsY := N72_2Fin.part_trace g2 hσ₁
  have hσ0 : 0 < σ₁ := N72_2Fin.time_pos hr (lt_of_le_of_lt zero_le hst) hσ₁ ((mp_cont h).mono g2) ((mp_inj h).mono g2) hYt.symm
  obtain ⟨α, hα⟩ := exists_seen ((mp_cont h).mono hsY) ((mp_inj h).mono hsY)
  rw [hYt] at hα
  obtain ⟨σ₀, hσ₀, key⟩ := N47_2Fin.prefixStep x.1 (x.1.arc t) 1 s t hr ⟨zero_le_one, le_rfl⟩ (N1_1.part_zero_one _).symm hst
  obtain ⟨a₀, haI, rfl⟩ := hα.surj ⟨hσ₀.1, hσ₀.2.le⟩
  have ha1 : a₀ < 1 := haI.2.lt_of_ne fun e => by rw [e, hα.one] at hσ₀; exact lt_irrefl _ hσ₀.2
  obtain ⟨d, hdB, hd, hσ⟩ := g3 (σ₁ * a₀) σ₁ (mul_nonneg hσ0.le haI.1) (mul_lt_of_lt_one_right hσ0 ha1) hσ₁.2
  set σ := Y.firstTime {tp d p.K (vw p e l M c n) g} with hσd
  have hσp : 0 ≤ σ := (mul_nonneg hσ0.le haI.1).trans hσ.1.le
  have hu : σ / σ₁ ∈ unitInterval := ⟨div_nonneg hσp hσ0.le, (div_le_one hσ0).2 hσ.2.le⟩
  have hau : a₀ < σ / σ₁ := (lt_div_iff₀ hσ0).2 (by rw [mul_comm]; exact hσ.1)
  have hu1 : σ / σ₁ < 1 := (div_lt_one hσ0).2 hσ.2
  obtain ⟨v, hv, hve⟩ := key (α (σ / σ₁)) ⟨hα.mono haI hu hau, by
    have := hα.mono hu ⟨zero_le_one, le_rfl⟩ hu1
    rwa [hα.one] at this⟩
  have h2 := hα.part (a := 0) ⟨le_rfl, zero_le_one⟩ hu hu.1
  rw [hα.zero, N1_1.part_part _ hσ₁ hu, mul_div_cancel₀ _ hσ0.ne'] at h2
  refine ⟨v, hv, g, d, hdB, σ, ⟨h, la, la0, lb, lb0, g4, hd, g1, g2, (mul_nonneg hσ0.le haI.1).trans_lt hσ.1, hσ.2.trans_le hσ₁.2, rfl, fun u hu' => ?_, hve.trans h2⟩⟩
  have hαG : Y.run u ∈ ((X.part 0 τ).map G).trace := by
    rw [← hpre, N15_1.trace_part Y le_rfl hσ₁.1 hσ₁.2]; exact ⟨u, ⟨hu'.1, hu'.2.trans hσ.2.le⟩, rfl⟩
  have hGi : InjOn G (X.part 0 τ).trace := fun y hy y' hy' he => by
    obtain ⟨ζ, b1, b2, rfl⟩ := hXr' y hy
    obtain ⟨ζ', b1', b2', rfl⟩ := hXr' y' hy'
    rw [hGv ζ b1 (b2.trans hn.2), hGv ζ' b1' (b2'.trans hn.2)] at he
    rw [sym_sE.inj (mem_ball_zero_iff.2 (b2.trans hn.2)) (mem_ball_zero_iff.2 (b2'.trans hn.2)) (OnePoint.coe_injective he)]
  obtain ⟨β, hβ⟩ := exists_seen (hGc.mono hsub) hGi
  rw [hβ.trace] at hαG
  obtain ⟨y, hy, hy'⟩ := hαG
  obtain ⟨ζ, b1, b2, rfl⟩ := hXr' y hy
  exact ⟨ζ, mem_ball_zero_iff.2 b2, by rw [← hy', hGv ζ b1 (b2.trans hn.2)]⟩

/-- **Chords are seen at a dense set of times before the full fusion.** (ADAPTED COPY of `picAll`: the charts are in a countable set which does not depend on the tests.) -/
theorem pic_list (h42 : N72_2Fin.Open42_2L) {p : ConeProfile} (hp : p.good) (hc : -2 < p.c) : ∃ F : Set SphereMap, F.Countable ∧
    ∀ S : WalkTests, Full (dual p.K) S → ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ s t : ℝ≥0, s < t → (∀ q < t, ¬x.1.allFused (N72_2Fin.markedWord p) q) →
      ∃ v ∈ Ioo s t, ∃ e l M c n a b g d σ, Pic p S x v e l M c n a b g d σ ∧ fc (el e l n) d.x ∈ F := by
  have hK : 4 < p.K := hp.1
  obtain ⟨S₀, hS₀, hSd⟩ := TopologicalSpace.exists_countable_dense ℝ
  obtain ⟨Q, hQ, hQd⟩ := TopologicalSpace.exists_countable_dense ℂ
  set S' : Set ℝ := S₀ \ range (N72_2Fin.markedWord p).gap with hS'
  have hSc : S'.Countable := hS₀.mono sdiff_subset
  have hSD : Dense S' := hSd.sdiff_finite (finite_range _)
  have hSm : ∀ e ∈ S', e ∈ Ioo 0 (2 * Real.pi) → ¬N72_2Fin.circleMark p e := fun e he hI hm => he.2 ((gap_iff hI).2 hm)
  have := hSc.to_subtype
  have := hQ.to_subtype
  let ι := S' × List Q × ℚ × ℚ × ℕ
  let L : ι → List ℂ := fun i => i.2.1.map Subtype.val
  obtain ⟨B, hB⟩ := exists_tips h42
  let F : Set SphereMap := ⋃ i : ι, ⋃ _ : Frm p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2,
    (fun d : Candidate => fc (el i.1 (L i) i.2.2.2.2) d.x) '' B p.K (vw p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2)
  refine ⟨F, countable_iUnion fun i => countable_iUnion fun h => (hB _ _ hK h.legal).1.image _, fun S hS => ?_⟩
  have hae : ∀ᵐ x ∂N72_3Fin.markedLaw p, ∀ i : ι, ∀ h : Frm p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2,
      (∃ a b, (Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a ∧ (∀ y : ℝ, |y| < 1 → a y = 0) ∧ Lift (ball 0 1) sE b ∧ (∀ y : ℝ, |y| < 1 → b y = 0)) ∧
        PreV (B p.K (vw p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2)) p S i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2 a b h x) ∧
      N72_2Fin.Fo.Reg (op p i.1 (L i) i.2.2.1 i.2.2.2.1) x.1 ∧ ∀ t ≤ (op p i.1 (L i) i.2.2.1 i.2.2.2.1).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 h.tie.geo).path p.K x.2).part 0 τ).map (chS (op p i.1 (L i) i.2.2.1 i.2.2.2.1)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun h => ?_
    obtain ⟨a, a1, a2⟩ := h.sym.exists_lift
    obtain ⟨b, b1, b2⟩ := sym_sE.exists_lift
    have h1 := one_lt_rn i.2.2.2.2
    have a1' : Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a := ⟨a1.1.mono (ball_subset_ball h1.le), fun z hz => a1.2 z (ball_subset_ball h1.le hz)⟩
    filter_upwards [pre_v h42 hK hS h (hB _ _ hK h.legal) a1' (fun y hy => a2 y (hy.trans h1)) b1 b2, (tie_follow hp hc h.tie).2] with x h2 h3
    exact ⟨⟨a, b, ⟨a1', fun y hy => a2 y (hy.trans h1), b1, b2⟩, h2⟩, h3⟩
  filter_upwards [hae, fine_ae hp hc, N72_2Fin.spanStep p hp hc] with x hx hW hsp s t hst hnf
  obtain ⟨hr, hA, hW0⟩ := hW
  have h0 : x.1.tip 0 = 1 := by
    have := N63_3Fin.tip_start (v := 1) hA (by rw [N72_3Fin.arg_1]; exact hW0)
    rwa [N72_3Fin.arg_1, N72_3Fin.cis_0] at this
  have ht' : s < (s + t) / 2 ∧ (s + t) / 2 < t := ⟨by rw [lt_div_iff₀ two_pos]; linarith, by rw [div_lt_iff₀ two_pos]; linarith⟩
  set t' := (s + t) / 2 with ht'd
  have hu := hsp t' fun q hq hf => hnf q (hq.trans_lt ht'.2) hf
  obtain ⟨e, heS, l, M, c, n, he, hl, hPw, hV, hne, hin, hwin⟩ := exists_slit hr h0 hu hSD hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  have hF : Frm p e (l'.map Subtype.val) M c n := ⟨hp, hc, he, hSm _ heS he, hPw, hwin⟩
  obtain ⟨⟨a, b, ⟨a1, a2, b1, b2⟩, hP⟩, hReg, hτ⟩ := hx (⟨e, heS⟩, l', M, c, n) hF
  have htt : t' ≤ (op p e (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec hF.tie.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  obtain ⟨τ, hτ1, hτ2⟩ := hτ t' htt
  obtain ⟨v, hv, g, d, hdB, σ, h9⟩ := pic_v hr ht'.1 hF a1 a2 b1 b2 hP hne hin hτ1 hτ2
  exact ⟨v, ⟨hv.1, hv.2.trans ht'.2⟩, _, _, _, _, _, _, _, _, _, _, h9,
    mem_iUnion.2 ⟨(⟨e, heS⟩, l', M, c, n), mem_iUnion.2 ⟨hF, mem_image_of_mem _ hdB⟩⟩⟩

end IGBlueprint.Lib.N72_8Fin.Ljp
