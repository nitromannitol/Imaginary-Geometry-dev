import IGBlueprint.Lib.N27_5Defs
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N23_1Strict
import IGBlueprint.Lib.N24_3MovingBankDifference
import IGBlueprint.Lib.N25_6Clock
import IGBlueprint.Lib.N29_1B
import IGBlueprint.Lib.N27_1Hyp
import IGBlueprint.Lib.N27_1Law
import IGBlueprint.Lib.N27_1Fields

/-! 27.5, ordinary pairs: the input from the bank statement. For two
rays of one ordinary family with proper background, arrival on the
same side forces arrival matching, and no reversed common piece exists. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

/-- On a proper ray sample the selected logarithm exponentiates to the
selected tip at every live time. -/
theorem sample_tip {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {b : Background}
    {k θ z : _} (hk : flowing k) (hfits : b.fits (.flow k 0 0)) (htop : b.U ≠ ⊤)
    {h : Ω → Fld b.U} {γ : Ω → Ray}
    (hs : RaySample b (.flow k 0 0) P z θ h γ) :
    ∀ᵐ x ∂P, ∀ s, Ray.live (around b.U z) (γ x) s →
      Complex.exp (Ray.logPath (around b.U z) (γ x) s) + z
        = Ray.atPoint b.U z (γ x) s := by
  set p : Seed := .flow k 0 0 with hpdef
  set V := around b.U z with hVdef
  have hp : p.good := by
    refine ⟨hk.1, ?_⟩
    simp [hpdef, Seed.flow]
    linarith [hk.2]
  have hq : p.q < 4 := by simpa [hpdef, Seed.flow] using hk.2
  have hprop := N25_1.properData_around hfits.1 hfits.2.1 htop hs.1 (θ * p.σ)
  have h22 : N27_1.H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
  have hex := N27_1.exhausts_exhauster h22 hp hprop
  have hsam := hs.2.2
  simp only [htop, ↓reduceIte] at hsam
  have hlv : ∀ᵐ y ∂maximal p V (fun w => b.m (w + z) + θ * p.σ), ∀ i,
      (y.1 i).admissibleTo ((y.1 i).exitTime (exhauster V i)) ∧
      (y.1 i).ordinaryTo ((y.1 i).exitTime (exhauster V i)) := by
    refine ae_all_iff.2 fun i => ?_
    have hl := N27_1.hasLawOn_maximal h22 hp hprop i
    have hP := N27_1.exitJoint_spec h22 hp hprop (hex.1 i).1
    have hO := (N23_1Strict.n23_1_strict p hp hq).2.1 V (exhauster V i) _ hprop (hex.1 i).1
    have h2 : ∀ᵐ y ∂(maximal p V (fun w => b.m (w + z) + θ * p.σ)).map
        (fun x => (x.1 i, x.2)),
        y.1.admissibleTo (y.1.exitTime (exhauster V i)) ∧
        y.1.ordinaryTo (y.1.exitTime (exhauster V i)) := by
      rw [hl.2]
      filter_upwards [hP.2.1, hO] with y hy hy'
      exact ⟨hy.2.1, hy'⟩
    exact ae_of_ae_map hl.1 h2
  have h3 := ae_of_ae_map hsam.1
    (show ∀ᵐ q ∂P.map (fun x => (γ x, moveField V z (θ * p.σ) (h x))), ∀ i,
      (q.1 i).admissibleTo ((q.1 i).exitTime (exhauster V i)) ∧
      (q.1 i).ordinaryTo ((q.1 i).exitTime (exhauster V i)) by
      rw [hsam.2]; exact hlv)
  filter_upwards [h3] with x hx s hlive
  set n := sInf {n | s ≤ Ray.endTime V (γ x) n} with hn
  have hsn : s ≤ Ray.endTime V (γ x) n := Nat.sInf_mem (s := {n | s ≤ Ray.endTime V (γ x) n}) hlive
  have hgeo : (Ray.atClock V (γ x) s).geometricTo s :=
    N25_6.atClock_geometric (fun m => (hx m).1) hlive
  have hat : (Ray.atClock V (γ x) s).atTip s := (hgeo.2.2.2 s le_rfl).2.1
  have hη : (Ray.atClock V (γ x) s).η s = (γ x n).η s := by
    show (γ x n).η (min s s) = _
    rw [min_self]
  have hne : (Ray.atClock V (γ x) s).η s ≠ 0 := by
    rw [hη]
    exact ((hx n).2.2.2 s hsn).1
  show Complex.exp ((Ray.atClock V (γ x) s).tipLog s) + z
    = (Ray.atClock V (γ x) s).η s + z
  rw [N29_1.exp_tipLog hat hne]

/-- A logarithm of `w - z` on a disk which misses `z`. -/
theorem ball_log (c z : ℂ) {r : ℝ} (hz : z ∉ closedBall c r) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball c r) ∧
      ∀ w ∈ ball c r, Complex.exp (L w) = w - z := by
  rcases le_or_gt r 0 with hr | hr
  · refine ⟨0, differentiableOn_const 0, fun w hw => ?_⟩
    rw [ball_eq_empty.2 hr] at hw
    exact absurd hw (notMem_empty _)
  have hcz : r < ‖c - z‖ := by
    rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at hz
    exact hz
  have h0 : c - z ≠ 0 := norm_pos_iff.1 (hr.trans hcz)
  have hslit : ∀ w ∈ ball c r, (w - z) / (c - z) ∈ Complex.slitPlane := by
    intro w hw
    have h1 : ‖(w - z) / (c - z) - 1‖ < 1 := by
      have : (w - z) / (c - z) - 1 = (w - c) / (c - z) := by
        rw [div_sub_one h0]
        congr 1
        ring
      rw [this, norm_div, div_lt_one (hr.trans hcz)]
      rw [mem_ball, dist_eq_norm] at hw
      exact hw.trans hcz
    have h2 := (Complex.abs_re_le_norm ((w - z) / (c - z) - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    exact Or.inl (by linarith [h2.1])
  refine ⟨fun w => Complex.log ((w - z) / (c - z)) + Complex.log (c - z),
    fun w hw => ?_, fun w hw => ?_⟩
  · exact (((((differentiableAt_id.sub_const z).div_const (c - z))).clog
      (hslit w hw)).add_const _).differentiableWithinAt
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit w hw)),
      Complex.exp_log h0, div_mul_cancel₀ _ h0]

/-- A chosen logarithm of `w - z` on a disk, moved by `j` turns. -/
def turnLog (c z : ℂ) (r : ℝ) (j : ℤ) : ℂ → ℂ := fun w =>
  Classical.epsilon (fun L : ℂ → ℂ => DifferentiableOn ℂ L (ball c r) ∧
    ∀ w ∈ ball c r, Complex.exp (L w) = w - z) w + fullTurn * j * Complex.I

theorem turnLog_over {c z : ℂ} {r : ℝ} (hz : z ∉ closedBall c r) (j : ℤ) :
    (⟨z, turnLog c z r j⟩ : Sheet).«over» (win (ball c r)) := by
  have hs := Classical.epsilon_spec (ball_log c z hz)
  have hO : points (win (ball c r)) = ball c r := isOpen_ball.interior_eq
  refine ⟨?_, fun w hw => ?_⟩
  · rw [hO]
    exact hs.1.add_const _
  · rw [hO] at hw
    show Complex.exp (_ + fullTurn * j * Complex.I) = w - z
    have h1 : Complex.exp (fullTurn * j * Complex.I) = 1 := by
      rw [show (fullTurn : ℂ) * j * Complex.I = j * (2 * π * Complex.I) by
        unfold fullTurn; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [Complex.exp_add, h1, mul_one]
    exact hs.2 w hw

theorem turnLog_branch {c z : ℂ} {r : ℝ} (hz : z ∉ closedBall c r) {w v : ℂ}
    (hw : w ∈ ball c r) (hv : Complex.exp v + z = w) :
    ∃ j : ℤ, turnLog c z r j w = v := by
  have hs := Classical.epsilon_spec (ball_log c z hz)
  have h1 := hs.2 _ hw
  have h2 : Complex.exp v = w - z := eq_sub_of_add_eq hv
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h2.trans h1.symm)
  refine ⟨j, ?_⟩
  unfold turnLog
  rw [hj]
  unfold fullTurn
  push_cast
  ring

theorem flow_insertion {k : ℝ} (hk : flowing k) (l : Sheet) :
    l.insertion (.flow k 0 0) = fun _ => 0 := by
  have hA := (N24_3.ordinary_flow_coefficients hk.1).1
  have hb : (Seed.flow k 0 0).b = 0 := rfl
  funext w
  simp [Sheet.insertion, hA, hb]

/-- Arrival matching on the same side and no reversed common piece, at
all fresh meetings in an inner disk. -/
theorem bank_step {k : ℝ} (hk : flowing k) (hB : Banks k)
    {X : Type} [MeasurableSpace X] (μ : Measure X) (U D : Window)
    (h : X → Fld U) (z : Fin 2 × ℕ → ℂ) (θ : Fin 2 → ℝ)
    (γ : X → Fin 2 × ℕ → Ray) (hU : Disk U) (hDU : points D ⊆ points U)
    (hf : OrdinaryFamily (Background.proper U (fun _ => 0)) k μ z (fun i => θ i.1) h γ) :
    ∀ᵐ x ∂μ, let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0);
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1);
      ∀ s t, a.freshAt b s t → a.pos s ∈ points D →
        (a.sameIn b s t → a.matchedIn b k s t) ∧
        ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v := by
  obtain ⟨-, hfits, hprob, hh, hsam, -⟩ := hf
  have htop : (Background.proper U (fun _ => 0)).U ≠ ⊤ := by
    intro e
    obtain ⟨c, r, -, hc⟩ := hU
    change U = ⊤ at e
    have hu : points U = univ := by rw [e]; rfl
    have hb : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← hu, hc]; exact isBounded_ball
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  set bg : Background := Background.proper U (fun _ => 0) with hbg
  have htipa := sample_tip hk hfits htop (hsam (0,0))
  have htipb := sample_tip hk hfits htop (hsam (1,0))
  have hp : (Seed.flow k 0 0).good := by
    refine ⟨hk.1, ?_⟩
    simp [Seed.flow]
    linarith [hk.2]
  -- countably many disks and sheets
  let ce : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let Good : ℕ × ℚ → Prop := fun i =>
    0 < (i.2 : ℝ) ∧ closedBall (ce i.1) i.2 ⊆ points D ∧
      z (0,0) ∉ closedBall (ce i.1) (i.2 : ℝ) ∧ z (1,0) ∉ closedBall (ce i.1) (i.2 : ℝ)
  have main : ∀ i : ℕ × ℚ, ∀ m n : ℤ, ∀ᵐ x ∂μ, Good i →
      let a := Passage.ray U (z (0,0)) (γ x (0,0)) k (θ 0);
      let b := Passage.ray U (z (1,0)) (γ x (1,0)) k (θ 1);
      ∀ s t, a.freshAt b s t → a.pos s ∈ ball (ce i.1) (i.2 : ℝ) →
        turnLog (ce i.1) (z (0,0)) i.2 m (Ray.atPoint U (z (0,0)) (γ x (0,0)) s)
          = Ray.logPath (around U (z (0,0))) (γ x (0,0)) s →
        turnLog (ce i.1) (z (1,0)) i.2 n (Ray.atPoint U (z (1,0)) (γ x (1,0)) t)
          = Ray.logPath (around U (z (1,0))) (γ x (1,0)) t →
        (a.sameIn b s t → a.matchedIn b k s t) ∧
        ¬ ∃ u ∈ a.I, ∃ v ∈ b.I, s < u ∧ v < t ∧ a.piece s u = b.piece t v := by
    intro i m n
    by_cases hi : Good i
    swap
    · exact ae_of_all _ fun x h => (hi h).elim
    set O : Window := win (ball (ce i.1) (i.2 : ℝ)) with hOdef
    have hOp : points O = ball (ce i.1) (i.2 : ℝ) := isOpen_ball.interior_eq
    have hOU : O ≤ U := by
      intro w hw
      have : w ∈ ball (ce i.1) (i.2 : ℝ) := hOp ▸ hw
      exact hDU (hi.2.1 (ball_subset_closedBall this))
    let va : View X := ⟨bg, .flow k 0 0,
      ⟨z (0,0), turnLog (ce i.1) (z (0,0)) i.2 m⟩, θ 0, h, fun x => γ x (0,0)⟩
    let vb : View X := ⟨bg, .flow k 0 0,
      ⟨z (1,0), turnLog (ce i.1) (z (1,0)) i.2 n⟩, θ 1, h, fun x => γ x (1,0)⟩
    have hva : va.valid μ k O :=
      ⟨hp, rfl, hfits, hh, hsam (0,0), hOU, turnLog_over hi.2.2.1 m⟩
    have hvb : vb.valid μ k O :=
      ⟨hp, rfl, hfits, hh, hsam (1,0), hOU, turnLog_over hi.2.2.2 n⟩
    obtain ⟨A, B, hA, hB', hAB⟩ := hB μ μ O va vb hprob hprob hva hvb
    filter_upwards [hA, hB'] with x hxa hxb _
    intro a b s t hfr hpos hma hmb
    have hread : va.read O x = vb.read O x := by
      show Sheet.field va.l O (.flow k 0 0) (h x) = Sheet.field vb.l O (.flow k 0 0) (h x)
      unfold Sheet.field
      rw [flow_insertion hk, flow_insertion hk]
    have h0 : ∀ w : ℂ, deck 0 w = w := fun w => by simp [deck]
    exact hAB x hxa x hxb hread 0 0 s t hfr (hOp.symm ▸ hpos)
      (hma.trans (h0 _).symm) (hmb.trans (h0 _).symm)
  have hall := ae_all_iff.2 fun i => ae_all_iff.2 fun m => ae_all_iff.2 fun n => main i m n
  filter_upwards [hall, htipa, htipb] with x hx hta htb
  intro a b s t hfr hpos
  have hsI : s ∈ a.I := hfr.1.2.1.1
  have htI : t ∈ b.I := hfr.2.1.2.1.1
  have hzpos : ∀ (c w : ℂ), Complex.exp w + c = a.pos s → c ≠ a.pos s := by
    intro c w hw e
    exact Complex.exp_ne_zero w (by rw [← add_right_cancel_iff (a := c), zero_add, hw, e])
  have hpa : a.pos s = Complex.exp (Ray.logPath (around U (z (0,0))) (γ x (0,0)) s)
      + z (0,0) := by
    show Complex.exp (deck 0 _) + _ = _
    simp [deck]
  have hpb : b.pos t = Complex.exp (Ray.logPath (around U (z (1,0))) (γ x (1,0)) t)
      + z (1,0) := by
    show Complex.exp (deck 0 _) + _ = _
    simp [deck]
  have hz0 : a.pos s ≠ z (0,0) := fun e => (hzpos _ _ hpa.symm) e.symm
  have hz1 : a.pos s ≠ z (1,0) := fun e => (hzpos _ _ (hpb.symm.trans hfr.2.2.symm)) e.symm
  -- a rational disk around the meeting point
  obtain ⟨i, hi, hmem⟩ : ∃ i : ℕ × ℚ, Good i ∧ a.pos s ∈ ball (ce i.1) (i.2 : ℝ) := by
    have hopen : IsOpen (points D ∩ ({z (0,0)}ᶜ ∩ {z (1,0)}ᶜ)) :=
      D.isOpen.inter (isOpen_compl_singleton.inter isOpen_compl_singleton)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen (a.pos s) ⟨hpos, hz0, hz1⟩
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt
      (a.pos s) (show (0:ℝ) < ε/4 by positivity)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε/4 < ε/2 by linarith)
    have hcl : closedBall (ce n) (r : ℝ) ⊆ ball (a.pos s) ε := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball]
      have h1 : dist (ce n) (a.pos s) < ε/4 := by rw [dist_comm]; exact hn
      linarith [dist_triangle w (ce n) (a.pos s)]
    refine ⟨(n, r), ⟨?_, fun w hw => (hsub (hcl hw)).1,
      fun hw => (hsub (hcl hw)).2.1 rfl, fun hw => (hsub (hcl hw)).2.2 rfl⟩, ?_⟩
    · exact lt_trans (by positivity) hr1
    · exact mem_ball.2 (hn.trans hr1)
  obtain ⟨m, hm⟩ := turnLog_branch hi.2.2.1 hmem hpa.symm
  obtain ⟨n, hn⟩ := turnLog_branch hi.2.2.2 hmem (hpb.symm.trans hfr.2.2.symm)
  have hata : Ray.atPoint U (z (0,0)) (γ x (0,0)) s = a.pos s :=
    (hta s hsI).symm.trans hpa.symm
  have hatb : Ray.atPoint U (z (1,0)) (γ x (1,0)) t = a.pos s :=
    ((htb t htI).symm.trans hpb.symm).trans hfr.2.2.symm
  exact hx i m n hi s t hfr hmem (by rw [hata]; exact hm) (by rw [hatb]; exact hn)

end IGBlueprint.Lib.N27_5
