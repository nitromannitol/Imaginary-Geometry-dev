import IGBlueprint.Lib.N72_5FinSld
import IGBlueprint.Lib.N72_5FinChd
import IGBlueprint.Lib.N72_5FinLoc
import IGBlueprint.Lib.N72_2FinAsm
import IGBlueprint.Lib.N72_2FinChG
import IGBlueprint.Lib.N72_2FinSpa

/-!
# Node 72.5, the walks: chords seen along the radial path

`Pic`: a prefix of the radial path is, in the coordinate of a slit domain, a prefix of a chord which ends at a candidate with all facts of `Chd`,
and the fields agree on a half disc about it. `pic_ae`: almost surely this holds at a dense set of times before the full fusion.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin IGBlueprint.Lib.N72_2Fin.Fo IGBlueprint.Lib.N6_3Nest
open IGBlueprint.Lib.N47_2Fin (Whole Seen exists_seen)

/-- The opening. -/
abbrev op (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) : Wop := wp (N72_2Fin.markedWord p) (ze e) l M c

/-- The word in the slit domain. -/
abbrev vw (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) : Word := cutW (Qm (ze e) l n) (op p e l M c).word

/-- The nest of half discs. -/
def nn (n : ℕ) : Nest := nst (rn n) ((2 * rn n + 1) / 3) ((rn n + 2) / 3)

/-- The slit domain and its window. -/
structure Frm (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) : Prop where
  good : p.good
  low : -2 < p.c
  mem : e ∈ Ioo 0 (2 * π)
  mark : ¬N72_2Fin.circleMark p e
  pw : Pw (ze e) l M c
  win : ∀ ζ ∈ cdisk 1, Qm (ze e) l n ζ ∈ Vp (ze e) l M c

variable {p : ConeProfile} {x : DiskPair} {e : ℝ} {l : List ℂ} {M c : ℝ} {n : ℕ}

theorem Frm.tie (h : Frm p e l M c n) : Tie p e (op p e l M c) := tie_wp h.good h.mem h.mark h.pw

theorem Frm.sym (h : Frm p e l M c n) : Sym (1 / rn n) (Qm (ze e) l n) := Qm_sym h.pw.z_pos h.pw.l_pos n

theorem Frm.legal (h : Frm p e l M c n) : (vw p e l M c n).legal :=
  cut_legal (one_lt_rn n) h.sym (tie_legal h.good h.low h.tie).1 (tie_legal h.good h.low h.tie)

/-- The chart of the disc in the coordinate of the chord. -/
def mp (p : ConeProfile) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) : SphereMap := fun y => pt ((op p e l M c).f (Qm (ze e) l n (mE y)))

/-- **A prefix of the radial path seen as a prefix of a chord.** -/
structure Pic (p : ConeProfile) (S : WalkTests) (x : DiskPair) (t : ℝ≥0) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (a b : ℂ → ℝ)
    (g : HField) (d : Candidate) (σ : ℝ) : Prop where
  frm : Frm p e l M c n
  la : Lift (ball 0 1) (Qm (ze e) l n) a
  la0 : ∀ y : ℝ, |y| < 1 → a y = 0
  lb : Lift (ball 0 1) sE b
  lb0 : ∀ y : ℝ, |y| < 1 → b y = 0
  fld : (lau (op p e l M c).word (Qm (ze e) l n) a).localField (nn n) p.K (XF frm.tie.geo p.K (-p.b) p.C x.2) =
    (lau (vw p e l M c n) sE b).localField (nn n) p.K g
  chd : Chd p.K S (vw p e l M c n) g d
  beg : (graphPath p.K (vw p e l M c n) g).start = pt 0
  sub : (graphPath p.K (vw p e l M c n) g).trace ⊆ closure half
  pos : 0 < σ
  lt : σ < 1
  sig : (graphPath p.K (vw p e l M c n) g).firstTime {tp d p.K (vw p e l M c n) g} = σ
  ins : ∀ u ∈ Icc 0 σ, ∃ ζ ∈ ball (0 : ℂ) (rn n), (graphPath p.K (vw p e l M c n) g).run u = pt (sE ζ)
  arc : x.1.arc t = ((graphPath p.K (vw p e l M c n) g).part 0 σ).map (mp p e l M c n)

/-- The facts at one slit domain. -/
def Pre (p : ConeProfile) (S : WalkTests) (e : ℝ) (l : List ℂ) (M c : ℝ) (n : ℕ) (a b : ℂ → ℝ) (h : Frm p e l M c n) (x : DiskPair) : Prop :=
  ((frm p e h.tie.geo).path p.K x.2).trace ⊆ closure half ∧ ∃ g, ((graphPath p.K (vw p e l M c n) g).start = pt 0 ∧ (graphPath p.K (vw p e l M c n) g).trace ⊆ closure half ∧ ∀ r s : ℝ, 0 ≤ r → r < s → s ≤ 1 →
      ∃ d, Chd p.K S (vw p e l M c n) g d ∧
        (graphPath p.K (vw p e l M c n) g).firstTime {tp d p.K (vw p e l M c n) g} ∈ Ioo r s) ∧
    (lau (op p e l M c).word (Qm (ze e) l n) a).localField (nn n) p.K (XF h.tie.geo p.K (-p.b) p.C x.2) =
      (lau (vw p e l M c n) sE b).localField (nn n) p.K g ∧
    ∀ T ∈ unitInterval, (∀ t ∈ Icc 0 T, ∃ z ∈ ball (0 : ℂ) (rn n), ((frm p e h.tie.geo).path p.K x.2).run t = pt (Qm (ze e) l n z)) →
      ((((frm p e h.tie.geo).path p.K x.2).part 0 T).map fun y =>
        pt (sE (Function.invFunOn (Qm (ze e) l n) (ball 0 1) (value y)))).Prefix (graphPath p.K (vw p e l M c n) g)

theorem pre_ae (h42 : N72_2Fin.Open42_2L) (hK : 4 < p.K) {S : WalkTests} (hS : Full (dual p.K) S) (h : Frm p e l M c n) {a b : ℂ → ℝ}
    (la : Lift (ball 0 1) (Qm (ze e) l n) a) (la0 : ∀ y : ℝ, |y| < 1 → a y = 0) (lb : Lift (ball 0 1) sE b) (lb0 : ∀ y : ℝ, |y| < 1 → b y = 0) :
    ∀ᵐ x ∂markedLaw p, Pre p S e l M c n a b h x := by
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
    (by linarith : (2 * rn n + 1) / 3 < (rn n + 2) / 3) hR la lb hm (chord_ae h42 hK h.legal hS)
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

/-! ### The chart of the disc -/

theorem Frm.im_nonneg (h : Frm p e l M c n) {ζ : ℂ} (hζ : ζ ∈ cdisk 1) : 0 ≤ (Qm (ze e) l n ζ).im := by
  have hb : ζ ∈ ball (0 : ℂ) (1 / rn n) := mem_ball_zero_iff.2 (hζ.2.trans_lt (one_lt_rn n))
  rcases hζ.1.eq_or_lt with h1 | h1
  · have e1 : ζ = ((ζ.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h1])
    have h2 : |ζ.re| < 1 / rn n := (Complex.abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hb)
    rw [e1]; exact (h.sym.real ζ.re h2).ge
  · exact (h.sym.up ζ hb h1).le

theorem Frm.up_of (h : Frm p e l M c n) {ζ : ℂ} (hb : ζ ∈ ball (0 : ℂ) (1 / rn n)) (h0 : 0 ≤ (Qm (ze e) l n ζ).im) : 0 ≤ ζ.im := by
  by_contra hc
  rw [not_le] at hc
  have hs : star ζ ∈ ball (0 : ℂ) (1 / rn n) := by rw [mem_ball_zero_iff] at hb ⊢; rwa [norm_star]
  have h1 := h.sym.up (star ζ) hs (by simpa using hc)
  rw [h.sym.conj_eq hb] at h1
  have h2 : (star (Qm (ze e) l n ζ)).im = -(Qm (ze e) l n ζ).im := by simp
  linarith

theorem mE_sE {ζ : ℂ} (h : ζ ∈ cdisk 1) (h1 : ‖ζ‖ < 1) : mE (pt (sE ζ)) = ζ := by
  have h2 := mE_kE h
  unfold kE at h2
  rwa [ite_eq_right (fun h3 => by rw [h3] at h1; simp at h1)] at h2

theorem mp_cont (h : Frm p e l M c n) : ContinuousOn (mp p e l M c n) (closure half) := by
  have h1 : ContinuousOn (fun y => Qm (ze e) l n (mE y)) (closure half) :=
    h.sym.diff.continuousOn.comp mE_cont fun y hy => mem_ball_zero_iff.2 ((mE_mem hy).2.trans_lt (one_lt_rn n))
  exact OnePoint.continuous_coe.comp_continuousOn ((N24_1Fin.continuousOn_f h.pw.z_pos).comp h1 fun y hy => h.im_nonneg (mE_mem hy))

theorem mp_inj (h : Frm p e l M c n) : InjOn (mp p e l M c n) (closure half) := fun y hy y' hy' he => by
  have h1 := chS_inj (o := op p e l M c) h.pw.z_pos (N4_5.pt_mem_closure_half (h.im_nonneg (mE_mem hy))) (N4_5.pt_mem_closure_half (h.im_nonneg (mE_mem hy'))) he
  have h2 : ∀ {y}, y ∈ closure half → mE y ∈ ball (0 : ℂ) (1 / rn n) := fun hy => mem_ball_zero_iff.2 ((mE_mem hy).2.trans_lt (one_lt_rn n))
  exact mE_inj hy hy' (h.sym.inj (h2 hy) (h2 hy') (OnePoint.coe_injective h1))

/-- **The matching of the times.** -/
theorem pic_of (hr : Whole x.1) {S : WalkTests} {s t : ℝ≥0} (hst : s < t) (h : Frm p e l M c n) {a b : ℂ → ℝ}
    (la : Lift (ball 0 1) (Qm (ze e) l n) a) (la0 : ∀ y : ℝ, |y| < 1 → a y = 0) (lb : Lift (ball 0 1) sE b) (lb0 : ∀ y : ℝ, |y| < 1 → b y = 0)
    (hP : Pre p S e l M c n a b h x) (hne : ∀ s ≤ t, x.1.tip s ≠ (op p e l M c).poleImage)
    (hin : ∀ s ≤ t, ∃ ζ ∈ ball (0 : ℂ) (rn n), Qm (ze e) l n ζ = (op p e l M c).inv (x.1.tip s))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ha : x.1.arc t = (((frm p e h.tie.geo).path p.K x.2).part 0 τ).map (chS (op p e l M c))) :
    ∃ v ∈ Ioo s t, ∃ g d σ, Pic p S x v e l M c n a b g d σ := by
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
  obtain ⟨d, hd, hσ⟩ := g3 (σ₁ * a₀) σ₁ (mul_nonneg hσ0.le haI.1) (mul_lt_of_lt_one_right hσ0 ha1) hσ₁.2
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
  refine ⟨v, hv, g, d, σ, ⟨h, la, la0, lb, lb0, g4, hd, g1, g2, (mul_nonneg hσ0.le haI.1).trans_lt hσ.1, hσ.2.trans_le hσ₁.2, rfl, fun u hu' => ?_, hve.trans h2⟩⟩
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

/-- **Chords are seen at a dense set of times.** -/
theorem pic_ae (h42 : N72_2Fin.Open42_2L) (hp : Fit p) {S : WalkTests} (hS : Full (dual p.K) S) :
    ∀ᵐ x ∂markedLaw p, N72_3Fin.Sound p x.1 ∧ ∀ s t : ℝ≥0, s < t → t ≤ T p x.1 →
      ∃ v ∈ Ioo s t, ∃ e l M c n a b g d σ, Pic p S x v e l M c n a b g d σ := by
  have hK : 4 < p.K := hp.1.1
  have hc := N72_3Fin.low hp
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
  have hae : ∀ᵐ x ∂markedLaw p, ∀ i : ι, ∀ h : Frm p i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2,
      (∃ a b, (Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a ∧ (∀ y : ℝ, |y| < 1 → a y = 0) ∧ Lift (ball 0 1) sE b ∧ (∀ y : ℝ, |y| < 1 → b y = 0)) ∧
        Pre p S i.1 (L i) i.2.2.1 i.2.2.2.1 i.2.2.2.2 a b h x) ∧
      N72_2Fin.Fo.Reg (op p i.1 (L i) i.2.2.1 i.2.2.2.1) x.1 ∧ ∀ t ≤ (op p i.1 (L i) i.2.2.1 i.2.2.2.1).time x.1,
        ∃ τ ∈ Icc (0 : ℝ) 1, x.1.arc t = (((frm p i.1 h.tie.geo).path p.K x.2).part 0 τ).map (chS (op p i.1 (L i) i.2.2.1 i.2.2.2.1)) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun h => ?_
    obtain ⟨a, a1, a2⟩ := h.sym.exists_lift
    obtain ⟨b, b1, b2⟩ := sym_sE.exists_lift
    have h1 := one_lt_rn i.2.2.2.2
    have a1' : Lift (ball 0 1) (Qm (ze i.1) (L i) i.2.2.2.2) a := ⟨a1.1.mono (ball_subset_ball h1.le), fun z hz => a1.2 z (ball_subset_ball h1.le hz)⟩
    filter_upwards [pre_ae h42 hK hS h a1' (fun y hy => a2 y (hy.trans h1)) b1 b2, (tie_follow hp.1 hc h.tie).2] with x h2 h3
    exact ⟨⟨a, b, ⟨a1', fun y hy => a2 y (hy.trans h1), b1, b2⟩, h2⟩, h3⟩
  filter_upwards [hae, N72_2Fin.lifeStep p hp.1 hc, N72_2Fin.spanStep p hp.1 hc,
    N72_3Fin.pairStep p hp _ (N72_3Fin.soundStep_of N72_3Fin.used72 p hp)] with x hx hW hsp hso
  refine ⟨hso, fun s t hst ht => ?_⟩
  have hr : Whole x.1 := hW.1
  have h0 : x.1.tip 0 = 1 := by
    have := N63_3Fin.tip_start (v := 1) hso.gen (by rw [N72_3Fin.arg_1]; exact hso.seed)
    rwa [N72_3Fin.arg_1, N72_3Fin.cis_0] at this
  have ht' : s < (s + t) / 2 ∧ (s + t) / 2 < t := ⟨by rw [lt_div_iff₀ two_pos]; linarith, by rw [div_lt_iff₀ two_pos]; linarith⟩
  set t' := (s + t) / 2 with ht'd
  have hT : (t' : ℝ≥0∞) < N72_2Fin.fusionTime p x.1 := by
    rw [← ENNReal.coe_toNNReal (hW.2 hp.2.2).ne]; exact ENNReal.coe_lt_coe.2 (ht'.2.trans_le ht)
  have hu := hsp t' fun q hq hf => absurd (sInf_le (show (q : ℝ≥0∞) ∈ {s : ℝ≥0∞ | ∃ t : ℝ≥0, s = t ∧ x.1.allFused (N72_2Fin.markedWord p) t} from ⟨q, rfl, hf⟩))
    (not_le.2 ((ENNReal.coe_le_coe.2 hq).trans_lt hT))
  obtain ⟨e, heS, l, M, c, n, he, hl, hPw, hV, hne, hin, hwin⟩ := exists_slit hr h0 hu hSD hQd
  obtain ⟨l', rfl⟩ : ∃ l' : List Q, l'.map Subtype.val = l :=
    ⟨l.attach.map fun q => ⟨q.1, hl q.1 q.2⟩, by simp [List.map_map, Function.comp_def]⟩
  have hF : Frm p e (l'.map Subtype.val) M c n := ⟨hp.1, hc, he, hSm _ heS he, hPw, hwin⟩
  obtain ⟨⟨a, b, ⟨a1, a2, b1, b2⟩, hP⟩, hReg, hτ⟩ := hx (⟨e, heS⟩, l', M, c, n) hF
  have htt : t' ≤ (op p e (l'.map Subtype.val) M c).time x.1 := by
    by_contra hcon
    exact (hReg.exit_spec hF.tie.geo).2.2.1 (hV _ (not_le.1 hcon).le)
  obtain ⟨τ, hτ1, hτ2⟩ := hτ t' htt
  obtain ⟨v, hv, g, d, σ, h9⟩ := pic_of hr ht'.1 hF a1 a2 b1 b2 hP hne hin hτ1 hτ2
  exact ⟨v, ⟨hv.1, hv.2.trans ht'.2⟩, _, _, _, _, _, _, _, _, _, _, h9⟩

end IGBlueprint.Lib.N72_5Fin
