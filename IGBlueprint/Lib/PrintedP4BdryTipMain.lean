import IGBlueprint.Lib.PrintedP4BdryTipAway
import IGBlueprint.Lib.PrintedP4BdryTipBase
import IGBlueprint.Lib.PrintedP4BdryTipLoc

/-!
# The rest of a line from the boundary at its tip

`BdryTipFuture` holds. Cover the tips which miss the other observations by countably many disks and
starting times; on each of them the stop of the line is a stop read from the far field, and the germ
at such a stop holds almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal NNRat

namespace IGBlueprint.PrintedIV.BdryTip

open InteractingSLE IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV
open QuantumZipper (H)

/-- A tip inside a disk is after the first exit from a smaller disk of some rational time. -/
theorem lt_tipExit_of_near {Ω : Type} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {ω : Ω}
    (hc : ContinuousOn (η ω) {t | (t : ℝ≥0∞) ≤ ζ ω}) {c : ℂ} {r : ℝ} {s : ℝ≥0} (hs0 : 0 < s)
    (hs : (s : ℝ≥0∞) < ζ ω) (hd : dist (η ω s) c < r / 2) (hr : 0 < r) :
    ∃ q0 : ℚ≥0, (q0 : ℝ≥0) < s ∧ (s : ℝ≥0∞) < tipExit q0 c r η ζ ω := by
  have hmem : s ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} := hs.le
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousWithinAt_iff.1 (hc s hmem) (r / 2) (half_pos hr)
  obtain ⟨u, hsu, huζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hsu' : s < u := ENNReal.coe_lt_coe.1 hsu
  set v : ℝ≥0 := min u (s + Real.toNNReal (ε / 2)) with hv
  have hsv : s < v := lt_min hsu' (lt_add_of_pos_right _ (Real.toNNReal_pos.2 (half_pos hε)))
  have hvζ : (v : ℝ≥0∞) ≤ ζ ω := (ENNReal.coe_le_coe.2 (min_le_left _ _)).trans huζ.le
  have hlo : max ((s : ℝ) - ε / 2) 0 < (s : ℝ) :=
    max_lt (by linarith) (NNReal.coe_pos.2 hs0)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn hlo
  have hy0 : (0 : ℝ) < y := (le_max_right _ _).trans_lt hy1
  have hy0' : 0 ≤ y := by exact_mod_cast hy0.le
  have hq : (((y.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (y : ℝ) := by
    have h1 : ((y.toNNRat : ℚ≥0) : ℚ) = y := Rat.coe_toNNRat y hy0'
    have h2 : (((y.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = (((y.toNNRat : ℚ≥0) : ℚ) : ℝ) := by
      norm_cast
    rw [h2, h1]
  have hqs : ((y.toNNRat : ℚ≥0) : ℝ≥0) < s := by
    rw [← NNReal.coe_lt_coe, hq]; exact hy2
  refine ⟨y.toNNRat, hqs, lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hsv)
    (le_min hvζ (le_sInf ?_))⟩
  rintro _ ⟨t, ⟨ht1, ht2, ht3⟩, rfl⟩
  refine ENNReal.coe_le_coe.2 (le_of_not_gt fun htv => ?_)
  have htd : dist t s < ε := by
    have h1 : (s : ℝ) - ε / 2 < (t : ℝ) := by
      have h2 : (y : ℝ) ≤ (t : ℝ) := hq.symm.le.trans (NNReal.coe_le_coe.2 ht1)
      exact ((le_max_left _ _).trans_lt hy1).trans_le h2
    have h3 : (t : ℝ) < (s : ℝ) + ε / 2 := by
      have h4 : (t : ℝ) < ((s + Real.toNNReal (ε / 2) : ℝ≥0) : ℝ) :=
        NNReal.coe_lt_coe.2 (htv.trans_le (min_le_right _ _))
      rwa [NNReal.coe_add, Real.coe_toNNReal _ (half_pos hε).le] at h4
    rw [NNReal.dist_eq, abs_lt]
    constructor <;> linarith
  have h5 := hnear (show t ∈ {t : ℝ≥0 | (t : ℝ≥0∞) ≤ ζ ω} from ht2) htd
  have h6 := dist_triangle (η ω t) (η ω s) c
  exact absurd ht3 (not_le.2 (by linarith))

/-- A rational centre near a point high above the line. -/
theorem exists_rat_near (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ c₂ : ℚ, dist p (⟨c₁, c₂⟩ : ℂ) < ε := by
  obtain ⟨c₁, a1, a2⟩ := exists_rat_btwn (show p.re - ε / 2 < p.re by linarith)
  obtain ⟨c₂, a3, a4⟩ := exists_rat_btwn (show p.im - ε / 2 < p.im by linarith)
  refine ⟨c₁, c₂, ?_⟩
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 : |(p - (⟨c₁, c₂⟩ : ℂ)).re| < ε / 2 := by
    rw [Complex.sub_re, abs_lt]
    show -(ε / 2) < p.re - (c₁ : ℝ) ∧ p.re - (c₁ : ℝ) < ε / 2
    constructor <;> linarith
  have h2 : |(p - (⟨c₁, c₂⟩ : ℂ)).im| < ε / 2 := by
    rw [Complex.sub_im, abs_lt]
    show -(ε / 2) < p.im - (c₂ : ℝ) ∧ p.im - (c₂ : ℝ) < ε / 2
    constructor <;> linarith
  linarith

/-- **The rest of a line from the boundary at its tip.** -/
theorem bdryTipFuture : BdryTipFuture := by
  intro Ω _ p q N P _ k hk b hb h hh hlaw x φ z θ η ζ γ hη hγ ξ σ ρ wh hσ hρ hσζ hord1 hord2
    hmono hmonoσ j i hj hlast h' W hT hW
  -- one disk and one starting time
  have key : ∀ (n : ℕ) (c₁ c₂ : ℚ) (q0 : ℚ≥0) (M : ℕ), ∀ᵐ ω ∂P,
      (1 / ((n : ℝ) + 1)) / 2 < (c₂ : ℝ) → ∀ s : ℝ≥0, (s : ℝ≥0∞) = σ j ω →
        Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω)
          (ball (⟨c₁, c₂⟩ : ℂ) ((1 / ((n : ℝ) + 1)) / 2)) →
        (q0 : ℝ≥0) < s →
        (s : ℝ≥0∞) < tipExit q0 (⟨c₁, c₂⟩ : ℂ) ((1 / ((n : ℝ) + 1)) / 8) (η i) (ζ i) ω →
        s < (M : ℝ≥0) → η i ω s ∈ H →
          ∀ᶠ m : ℕ in atTop,
            ((bdryStage (W ω) (η i ω) (ζ i ω) (x i)).liftedFuture s,
              (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).active k (h' ω) s)
              ∈ capSet k ((1 / 2 : ℝ) ^ m) := by
    intro n c₁ c₂ q0 M
    by_cases hc : (1 / ((n : ℝ) + 1)) / 2 < (c₂ : ℝ)
    swap
    · exact ae_of_all _ fun _ h => absurd h hc
    obtain ⟨c, hcdef⟩ : ∃ c : ℂ, c = ⟨c₁, c₂⟩ := ⟨_, rfl⟩
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; positivity
    rw [← hδdef] at hc
    rw [← hcdef, ← hδdef]
    have hcim : δ / 2 < c.im := by rw [hcdef]; exact hc
    choose F hF hFae using fun u : ℝ≥0∞ => stop_local P k hk b hb h hh hlaw x φ z θ η ζ γ hη
      hγ ξ σ ρ wh hσζ hord1 hord2 hmonoσ j i hj c (δ / 3) (δ / 2) (by linarith) (by linarith)
      hcim u
    obtain ⟨G, hGm, hG⟩ := germ_family k hk.1 (aFam (x i)) (measurable_aFam (x i))
      (fun y => continuous_recStage_W (x i) y.2 y.1.toNNReal)
      (fun y => recStage_W_zero (x i) y.2 y.1.toNNReal) (x i)
      (φ i * QuantumZipper.chiC k) c δ hδ
    have hnot := ae_not_bad P k hk b hb h hlaw (x i) (φ i) (η i) (ζ i) (hη i) c δ hδ q0
      (M : ℝ≥0) F hF G hGm hG
    have hFq : ∀ᵐ ω ∂P, ∀ u : ℚ≥0,
        Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) (ball c (δ / 2)) →
          (σ j ω ≤ ((u : ℝ≥0) : ℝ≥0∞) ↔
            (restrictField (win (points hWin \ closedBall c (δ / 3))) (h ω),
              linePast (η i) (ζ i) ((u : ℝ≥0) : ℝ≥0∞) ω) ∈ F ((u : ℝ≥0) : ℝ≥0∞)) :=
      ae_all_iff.2 fun u => hFae _
    have hbase := ae_bdry_base P k hk b h (x i) (φ i) (η i) (ζ i) (hη i)
    filter_upwards [hnot, hFq, hbase, hW] with ω a1 a2 ⟨hcont, _, hgen⟩ hWω
    intro _ s hs hdisj hq0 hexit hsM hH
    obtain ⟨hXg, hXi⟩ := hgen (W ω) hWω.2.2
    obtain ⟨T, hTdef⟩ : ∃ T : ℝ≥0∞,
        T = min (tipExit q0 c (δ / 8) (η i) (ζ i) ω) ((M : ℝ≥0) : ℝ≥0∞) := ⟨_, rfl⟩
    have hsT : (s : ℝ≥0∞) < T := by
      rw [hTdef]; exact lt_min hexit (ENNReal.coe_lt_coe.2 hsM)
    have hTζ : T ≤ ζ i ω := by
      rw [hTdef]; exact (min_le_left _ _).trans tipExit_le
    have hTtop : T ≠ ⊤ := by
      rw [hTdef]; exact ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    set Tn := T.toNNReal with hTn
    have hTc : (Tn : ℝ≥0∞) = T := ENNReal.coe_toNNReal hTtop
    have hs0 : 0 < s := lt_of_le_of_lt bot_le hq0
    have hsTn : s < Tn := ENNReal.coe_lt_coe.1 (lt_of_lt_of_eq hsT hTc.symm)
    obtain ⟨lam, hlam⟩ : ∃ lam, lam = lamZ q0 c (δ / 8) (M : ℝ≥0) (linePast (η i) (ζ i) ⊤ ω) :=
      ⟨_, rfl⟩
    have hlam' : lam = lineRec (η i) (ζ i)
        ![tipStart q0 (ζ i), fun ω => min (tipExit q0 c (δ / 8) (η i) (ζ i) ω)
          ((M : ℝ≥0) : ℝ≥0∞)] ω := by rw [hlam, lamZ_past hcont]
    have hrT : recT lam = T := by rw [hlam', hTdef]; rfl
    have hrY : recY lam = linePast (η i) (ζ i) T ω := by rw [hlam', hTdef]; rfl
    have hstop : stopAt F lam (restrictField (win (points hWin \ closedBall c (δ / 3))) (h ω))
        = (s : ℝ≥0∞) := by
      unfold stopAt firstSat
      rw [hrT, hrY]
      refine min_iInf_nnrat_le (a := (s : ℝ≥0∞)) (u := T) (fun u hu => ?_) hsT.le
      show (_, pastOf (linePast (η i) (ζ i) T ω) u) ∈ F _ ↔ _
      rw [pastOf_linePast hu, hs]
      exact (a2 u hdisj).symm
    have hy : ∀ r : ℚ≥0, (r : ℝ≥0) ≤ Tn →
        (linePast (η i) (ζ i) T ω).2 r - (x i : ℂ)
          = (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).η r := by
      intro r hr
      have h1 : ((r : ℝ≥0) : ℝ≥0∞) ≤ T := le_of_le_of_eq (ENNReal.coe_le_coe.2 hr) hTc
      show η i ω (min (min ((r : ℝ≥0) : ℝ≥0∞) T) (ζ i ω)).toNNReal - (x i : ℂ)
        = η i ω (min ((r : ℝ≥0) : ℝ≥0∞) (ζ i ω)).toNNReal - (x i : ℂ)
      rw [min_eq_left h1]
    have hsζ : (s : ℝ≥0∞) ≤ ζ i ω := hsT.le.trans hTζ
    have hηs : (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).η s = η i ω s - (x i : ℂ) := by
      show η i ω (min (s : ℝ≥0∞) (ζ i ω)).toNNReal - (x i : ℂ) = _
      rw [min_eq_left hsζ, ENNReal.toNNReal_coe]
    have hTl : (Tn : ℝ≥0∞) ≤ (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).life :=
      le_of_eq_of_le hTc hTζ
    have hd : dist ((bdryStage (W ω) (η i ω) (ζ i ω) (x i)).η s + (x i : ℂ)) c < 3 * δ / 16 := by
      rw [hηs, sub_add_cancel]
      have h1 : dist (η i ω s) c < δ / 8 := by
        by_contra hfar
        have hmem : s ∈ farTimes q0 c (δ / 8) (η i) (ζ i) ω := ⟨hq0.le, hsζ, not_lt.1 hfar⟩
        exact absurd hexit (not_lt.2 (tipExit_le_of_mem hmem))
      linarith
    have hiff := germ_iff (a := bdryStage (W ω) (η i ω) (ζ i ω) (x i)) hXg hWω.1 hWω.2.1 rfl hXi
      (k := k) (x := x i) (a' := φ i * QuantumZipper.chiC k) (c := c) (δ := δ) (G := G) hG
      (s := s) (T := Tn) hs0 hsTn hTl (y := linePast (η i) (ζ i) T ω) hy hd (h ω)
    rw [hTc] at hiff
    have hback : back (-(x i)) (-(φ i * QuantumZipper.chiC k)) (h ω) = h' ω :=
      (eq_back (translate_symm (hT ω))).symm
    rw [hback] at hiff
    refine hiff.1 (by_contra fun hG' => a1 ?_)
    have heta : recEta (x i) (linePast (η i) (ζ i) T ω).2 Tn s
        = (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).η s := by
      have h1 := recStage_eq (a := bdryStage (W ω) (η i ω) (ζ i ω) (x i)) hXg hWω.1 hWω.2.1 rfl
        hXi hTl (x := x i) (y := linePast (η i) (ζ i) T ω) hy
      have h2 := congrArg (fun d : Stage => d.η s) h1
      refine h2.trans ?_
      show (bdryStage (W ω) (η i ω) (ζ i ω) (x i)).η (min Tn s) = _
      rw [min_eq_right hsTn.le]
    rw [← hlam]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [hstop]; exact ENNReal.coe_lt_coe.2 hq0
    · dsimp only
      rw [hstop, hrT]; exact hsT
    · dsimp only
      rw [hstop, hrT, hrY, ENNReal.toNNReal_coe, ← hTn, heta, hηs, Complex.sub_im,
        Complex.ofReal_im, sub_zero]
      exact hH
    · dsimp only
      rw [hstop, hrT, hrY, ENNReal.toNNReal_coe]
      exact hG'
  -- the cover
  have hall :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun c₁ => ae_all_iff.2 fun c₂ => ae_all_iff.2 fun q0 =>
      ae_all_iff.2 fun M => key n c₁ c₂ q0 M
  have hbase := ae_bdry_base P k hk b h (x i) (φ i) (η i) (ζ i) (hη i)
  filter_upwards [hall, hbase] with ω hA ⟨hcont, hη0, _⟩ s hs hsζ hsH hsT
  have hclosed : IsClosed (otherSeenBdry η z γ k θ ξ σ ρ wh i ω) :=
    isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ => by
      unfold fullSeen
      rcases ξ l with a | a
      · exact isClosed_closure
      · show IsClosed (if wh l then _ else _)
        split_ifs <;> exact isClosed_closure
  obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.mem_nhds_iff.1 (hclosed.isOpen_compl.mem_nhds hsT)
  have him : 0 < (η i ω s).im := hsH
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ₀ him)
  have hδ : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hn1 : 1 / ((n : ℝ) + 1) < δ₀ := hn.trans_le (min_le_left _ _)
  have hn2 : 1 / ((n : ℝ) + 1) < (η i ω s).im := hn.trans_le (min_le_right _ _)
  obtain ⟨c₁, c₂, hcd⟩ := exists_rat_near (η i ω s)
    (show 0 < (1 / ((n : ℝ) + 1)) / 16 by positivity)
  have hcim : (1 / ((n : ℝ) + 1)) / 2 < (c₂ : ℝ) := by
    have h1 := (Complex.abs_im_le_norm (η i ω s - (⟨c₁, c₂⟩ : ℂ))).trans_lt
      (by rwa [Complex.dist_eq] at hcd)
    rw [Complex.sub_im, abs_lt] at h1
    have h2 : (⟨c₁, c₂⟩ : ℂ).im = (c₂ : ℝ) := rfl
    rw [h2] at h1
    linarith [h1.2]
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [h0, hη0, Complex.ofReal_im] at him
    exact lt_irrefl _ him
  obtain ⟨q0, hq0, hexit⟩ := lt_tipExit_of_near hcont (c := (⟨c₁, c₂⟩ : ℂ))
    (r := (1 / ((n : ℝ) + 1)) / 8) hs0 hsζ (by linarith) (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt s
  have hdisj : Disjoint (otherSeenBdry η z γ k θ ξ σ ρ wh i ω)
      (ball (⟨c₁, c₂⟩ : ℂ) ((1 / ((n : ℝ) + 1)) / 2)) := by
    refine disjoint_left.2 fun w hw hb' => ?_
    have h1 : w ∈ ball (η i ω s) δ₀ := by
      rw [mem_ball] at hb' ⊢
      have h2 := dist_triangle w (⟨c₁, c₂⟩ : ℂ) (η i ω s)
      rw [dist_comm (⟨c₁, c₂⟩ : ℂ) (η i ω s)] at h2
      linarith
    exact hsub h1 hw
  filter_upwards [hA n c₁ c₂ q0 M hcim s hs hdisj hq0 hexit hM hsH] with m hm
  exact hm

end IGBlueprint.PrintedIV.BdryTip
