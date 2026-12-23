import IGBlueprint.Lib.N79_1FedTsdSid
import IGBlueprint.Lib.N79_1FedTsdWin

/-!
# `TurnSide` of node 79.1

`turnSide_of : DiskFollowStep → TurnSide`. The only open input is the followed line in a disk, which `follows_edge_of_four` has as a hypothesis too; it gives
the absolute heights of the path before the contact.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1FedTsd

open IGBlueprint IGBlueprint.Lib IGBlueprint.QLines IGBlueprint.AnnularCut IGBlueprint.Lib.N79_1Fed
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N79_1RulOrd (Graph full Tail deck_eq)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1Pos (time_in)
open IGBlueprint.Lib.N79_1Clo (trim)
open IGBlueprint.Lib.N79_1RulBas (EFits Along Win along_of lift_line back off_down)
open IGBlueprint.Lib.N79_1RulSty (off_up)

attribute [-instance] curveTopology

/-- After the time `τ` the curve `E` runs on `γ`, which near the contact is off the side `U` of the low points. -/
theorem stay_off {E : Curve} (hE : ∀ s ∈ Icc (0:ℝ) 1, E.run s = pt (value (E.run s))) {τ y b r₀ : ℝ} (hτ : τ ∈ Ioo (0:ℝ) 1) (hb : τ < b) {γ : ℝ≥0 → ℂ}
    (hγ : EFits E y 0 b γ) {T U : Set ℂ} {Y : ℂ} (hY : value (E.run τ) = Y) (hU : ∀ᶠ z in 𝓝 Y, back 0 z ∈ range γ → z ∉ U) (h0 : 0 < r₀)
    (hL : ∀ w, Low T Y r₀ w → w ∈ U) : ∃ r > 0, ∃ δ > 0, ∀ σ ∈ Ioo τ (τ + δ), σ < 1 → ¬ Low T Y r (value (E.run σ)) := by
  have hc : ContinuousAt (fun s => value (E.run s)) τ := (value_cont hE).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have h1 : ∀ᶠ s in 𝓝 τ, back 0 (value (E.run s)) ∈ range γ → value (E.run s) ∉ U := by
    have h2 : Tendsto (fun s => value (E.run s)) (𝓝 τ) (𝓝 Y) := by rw [← hY]; exact hc
    exact h2.eventually hU
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨-, -, ρ, -, hρ⟩ := hγ
  refine ⟨r₀, h0, min δ (b - τ), lt_min hδ (by linarith), fun σ hσ _ hlow => ?_⟩
  have h4 := min_le_left δ (b - τ)
  have h5 := min_le_right δ (b - τ)
  refine h3 (y := σ) (by rw [Real.dist_eq, abs_of_pos (by linarith [hσ.1])]; linarith [hσ.2]) ?_ (hL _ hlow)
  rw [hρ σ ⟨by linarith [hσ.1, hτ.1], by linarith [hσ.2]⟩]
  exact mem_range_self _

theorem EFits.le {R : Curve} {y d a a' : ℝ} {γ : ℝ≥0 → ℂ} (h : EFits R y d a' γ) (ha : a ≤ a') : EFits R y d a γ :=
  ⟨h.1, h.2.1, h.2.2.choose, h.2.2.choose_spec.1, fun t ht => h.2.2.choose_spec.2 t ⟨ht.1, ht.2.trans ha⟩⟩

/-- **`TurnSide`**, from the followed line in a disk. -/
theorem turnSide_of (hD : DiskFollowStep) : TurnSide := by
  intro p I hp hI hs ht x hx L hL
  filter_upwards [refs_lines ⟨hp, hI, hs, ht, hx, hL⟩, sided_ref hD p I hp hI hs ht x hx L hL, turnStep_of hD transportStep p I hp hI hs ht x hx L hL,
    N79_1FedMis.missStep p I hp hI hs ht x hx L hL] with w w1 w2 w3 w4 A hA h hh c ε y a t τ hR t' ht' k hk
  have H := w1 h hh
  rcases hR.time.2.eq_or_lt with hτ1 | hτ1
  · exact ⟨1, one_pos, 1, one_pos, fun σ hσ h1 => absurd h1 (not_lt.2 (by rw [← hτ1]; exact hσ.1.le))⟩
  have hτ : τ ∈ Ioo (0:ℝ) 1 := ⟨hR.time.1, hτ1⟩
  have gr := line_graph hx.1 hA
  have ht0 : 0 < t := hR.pos.trans hR.lt
  have hfT : fullTurn = 2 * π := rfl
  have it : t ∈ Icc (0:ℝ) 1 := ⟨ht0.le, hR.lt1.le⟩
  have it' : t' ∈ Icc (0:ℝ) 1 := ⟨ht'.1, (ht'.2.trans hR.lt1).le⟩
  have eA : value (A.run t) = ext A t := (Graph.ext_mid it).symm
  have hre : (ext A t).re = 0 := by
    obtain ⟨z, hz, e⟩ := hR.base
    rw [← eA, ← e]; exact hz
  set q : ℝ := (ext A t).im with hq
  have eq1 : ext A t = (q : ℂ) * Complex.I := Complex.ext (by rw [hre]; simp) (by simp [hq])
  have eq2 : ext A t' = ((q + fullTurn * k : ℝ) : ℂ) * Complex.I := by
    rw [Graph.ext_mid it', hk, eA, eq1, hfT]
    show _ + _ = _
    push_cast; ring
  have hre' : (ext A t').re = 0 := by rw [eq2]; simp
  have him' : (ext A t').im = q + fullTurn * k := by rw [eq2]; simp
  have rA : A.run t = pt ((q : ℂ) * Complex.I) := by rw [← eq1, gr.pt_ext it]
  have rA' : A.run t' = pt (((q + fullTurn * k : ℝ) : ℂ) * Complex.I) := by rw [← eq2, gr.pt_ext it']
  have hj : q ∉ jumps I := by have := w4 A hA h hh |>.1 t ⟨ht0, hR.lt1⟩ hR.base; rwa [show hgtA A t = q by unfold hgtA; rw [eA]] at this
  have ht0' : 0 < t' := by
    refine lt_of_le_of_ne ht'.1 fun e => hj ⟨-k, .inl ?_⟩
    have h1 := gr.ext_zero
    rw [e, eq2] at h1
    have h2 := congrArg Complex.im h1
    simp at h2
    rw [hfT] at h2; push_cast; linarith
  have hb' : A.run t' ∈ I.base := by rw [rA']; exact ⟨_, by simp, rfl⟩
  have hj' : q + fullTurn * k ∉ jumps I := by
    have := w4 A hA h hh |>.1 t' ⟨ht0', ht'.2.trans hR.lt1⟩ hb'
    rwa [show hgtA A t' = q + fullTurn * k by unfold hgtA; rw [← Graph.ext_mid it', him']] at this
  -- the line of the edge at the earlier contact
  obtain ⟨c', ε', y₁, a', b', e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hR.past t' ht' hb'
  obtain ⟨ha', hat', y', rfl⟩ : 0 < a' ∧ a' < t' ∧ ∃ x : ℚ, y₁ = x := e5.resolve_left fun h => ht0'.ne' h.1
  have hO' : OkT p I (mid I x) c' ε' y' := ⟨e1, e2, e3, e4, e6⟩
  have simp_ : ∀ {c ε y : ℚ}, OkT p I (mid I x) c ε y → (I.edgeLine p false c ε y h).Simple ∧
      ∀ s ∈ Icc (0:ℝ) 1, (I.edgeLine p false c ε y h).run s = pt (value ((I.edgeLine p false c ε y h).run s)) := fun hO => by
    obtain ⟨-, -, -, -, -, hin⟩ := H.edged _ _ _ hO
    exact ⟨(edge_closed hin).1, fun s hs => ((edge_closed hin).2 s hs).1⟩
  obtain ⟨τ', hτ', r1, hback⟩ := time_in hA.1 (simp_ hO').1 ha'.le hat' e7 e8.le e9
  have d1 := line_data hp H hR.ok hτ (hR.at_time.trans rA) hj
  have d2 := line_data hp H hO' hτ' (r1.trans rA') hj'
  have hq0 : ∀ {z : ℝ}, z ∉ jumps I → z ≠ I.driver := fun hz e => hz ⟨0, .inl (by rw [e]; simp)⟩
  obtain ⟨o1, o2⟩ := contact_order gr ht0' ht'.2 hre' hre
  rw [him', ← hq] at o1 o2
  -- the start of the line `E`
  obtain ⟨u, hu, hus⟩ := (w4 A hA h hh).2 a t hR.pos.le hR.lt hR.lt1.le
  have huI : u ∈ Ioo (0:ℝ) 1 := ⟨hR.pos.trans hu.1, hu.2.trans hR.lt1⟩
  have hus' : ext A u ∈ I.openStrip := by
    obtain ⟨z, hz, e⟩ := hus
    rw [Graph.ext_mid ⟨huI.1.le, huI.2.le⟩, ← e]; exact hz
  obtain ⟨s1, s2⟩ := edge_side hp hI (by exact_mod_cast hR.ok.pos) hR.ok.small gr hA.1 (H.edged _ _ _ hR.ok) hR.pos hR.lt hR.lt1 hR.sub hτ hR.at_time hre
    ⟨u, hu, hus', w3 A hA h hh t ⟨ht0, hR.lt1⟩ hR.past u ⟨huI.1, hu.2⟩ hus, w2 A hA h hh u huI hus⟩
  rw [← hq] at s1 s2
  have hyq : (y:ℝ) ≠ q := by
    rcases lt_or_gt_of_ne (hq0 hj) with h1 | h1
    · exact (s2 h1).ne'
    · exact (s1 h1).ne
  -- a small window at the earlier contact
  have hqc := (small_win H hR.ok hτ (hR.at_time.trans rA) one_pos).1
  obtain ⟨-, c₂, ε₂, y₂, hO₂, -, g2, a₁, b₁, g3, g4, g5, g6, g7⟩ := small_win H hO' hτ' (r1.trans rA') (r := min (ε - |q - c|) |q - y|)
    (lt_min (by linarith) (abs_pos.2 (sub_ne_zero.2 hyq.symm)))
  have n1 := g2.trans_le (min_le_left _ _)
  have n2 := g2.trans_le (min_le_right _ _)
  obtain ⟨a₂, b₂, l1, l2, l3, l4, l5⟩ := hback a₁ b₁ g3 g4 g5 g6
  obtain ⟨a₃, b₃, m1, m2, m3, m4, m5⟩ := trim ⟨ht0', ht'.2.trans hR.lt1⟩ l2 l3 (N63_1Fin.subarc_trans l5 g7)
  have hW : Win p I h false A t' (q + fullTurn * k) c₂ ε₂ y₂ a₃ b₃ :=
    ⟨by exact_mod_cast hO₂.pos, hO₂.small, hO₂.near, hO₂.ready, m1, m2, m3, m4, m5⟩
  obtain ⟨-, -, -, α, hα, al⟩ := along_of gr hW (simp_ hO₂).1 (-k)
  have hnest : |(c₂:ℝ) - (c + fullTurn * k)| + ε₂ ≤ ε := by
    have h1 := abs_sub_le (c₂:ℝ) (q + fullTurn * k) (c + fullTurn * k)
    rw [add_sub_add_right_eq_sub] at h1
    linarith
  have hy₂ : |((y₂:ℝ) - fullTurn * k) - q| < |q - y| := by
    have h1 := abs_sub_le (y₂:ℝ) c₂ (q + fullTurn * k)
    have h2 := hO₂.near
    rw [show (y₂:ℝ) - fullTurn * k - q = y₂ - (q + fullTurn * k) by ring]
    linarith
  set b := max α ((τ + 1) / 2) with hbd
  have hb1 : b ∈ Ico (0:ℝ) 1 := ⟨hα.1.trans (le_max_left _ _), max_lt hα.2 (by linarith)⟩
  have hbτ : τ < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  obtain ⟨P1, P2⟩ := H.pair c ε y c₂ ε₂ y₂ k hR.ok hO₂ hnest b hb1
  obtain ⟨pf, tf, -⟩ := lift_line gr (-k)
  have hft : (deck (-k) ∘ ext A) t' = value (A.run t) := by
    show deck (-k) (ext A t') = _
    rw [deck_eq, eq2, eA, eq1]; push_cast; ring
  have hd0 : fullTurn * (k:ℝ) + fullTurn * ((-k : ℤ) : ℝ) = 0 := by push_cast; ring
  have hWim : (deck (-k) ((I.driver : ℂ) * Complex.I)).im = I.driver - fullTurn * k := by rw [deck_eq]; simp; ring
  have hYim : (value (A.run t)).im = q := by rw [eA]
  have hYre : (value (A.run t)).re = 0 := by rw [eA, hre]
  have hEv := (simp_ hR.ok).2
  have hEτ : value ((I.edgeLine p false c ε y h).run τ) = value (A.run t) := by rw [hR.at_time]
  have hkr : ∀ {j : ℝ}, 0 < fullTurn * j → 0 < j := fun hj => (mul_pos_iff_of_pos_left Real.two_pi_pos).1 hj
  rcases lt_or_gt_of_ne (hq0 hj) with hc | hc
  · -- the contacts are below the start
    have hk0 : 0 < k := by exact_mod_cast hkr (show 0 < fullTurn * (k:ℝ) by linarith [o2 hc])
    have hside : q + fullTurn * k < I.driver := by
      rcases lt_or_gt_of_ne (hq0 hj') with h1 | h1
      · exact h1
      · exact (one_side hp k d1 d2 hc h1).elim
    have hyc := s2 hc
    rw [abs_of_neg (show q - (y:ℝ) < 0 by linarith)] at hy₂
    obtain ⟨γ, γ', f1, f2, f3⟩ := P2 hk0 (by linarith [(abs_lt.1 hy₂).2])
    obtain ⟨ρ, l⟩ := al _ _ _ (EFits.le f2 (le_max_left _ _))
    rw [hd0] at l
    have hev := off_down pf l
    rw [hft] at hev
    refine stay_off hEv hτ hbτ f1 hEτ (hev.mono fun z hz hzr => hz (f3 hzr)) (r₀ := min x (I.driver - fullTurn * k - q))
      (lt_min hx.1 (by linarith)) fun w hw => ?_
    obtain ⟨v, v1, v2, v3⟩ := low_joined gr k hYre (min_le_left _ _) (by
      rw [hYim, hWim, abs_sub_comm, abs_of_pos (by linarith)]; exact min_le_right _ _) hw
    exact low_down pf tf (by rw [hYim, hWim]; exact min_le_right _ _) v1 v2 v3
  · -- the contacts are above the start
    have hk0 : k < 0 := by
      have h1 := hkr (j := -(k:ℝ)) (by linarith [o1 hc])
      exact_mod_cast (show (k:ℝ) < 0 by linarith)
    have hside : I.driver < q + fullTurn * k := by
      rcases lt_or_gt_of_ne (hq0 hj') with h1 | h1
      · refine (one_side hp (Y := q + fullTurn * k) (-k) d2 ?_ h1 ?_).elim <;> rw [show q + fullTurn * (k:ℝ) + fullTurn * ((-k : ℤ) : ℝ) = q by push_cast; ring]
        · exact d1
        · exact hc
      · exact h1
    have hyc := s1 hc
    rw [abs_of_pos (show 0 < q - (y:ℝ) by linarith)] at hy₂
    obtain ⟨γ, γ', f1, f2, f3⟩ := P1 hk0 (by linarith [(abs_lt.1 hy₂).1])
    obtain ⟨ρ, l⟩ := al _ _ _ (EFits.le f2 (le_max_left _ _))
    rw [hd0] at l
    have hev := off_up pf l
    rw [hft] at hev
    refine stay_off hEv hτ hbτ f1 hEτ (hev.mono fun z hz hzr => hz (f3 hzr)) (r₀ := min x (q - (I.driver - fullTurn * k)))
      (lt_min hx.1 (by linarith)) fun w hw => ?_
    obtain ⟨v, v1, v2, v3⟩ := low_joined gr k hYre (min_le_left _ _) (by
      rw [hYim, hWim, abs_of_pos (by linarith)]; exact min_le_right _ _) hw
    exact low_up pf tf (by rw [hYim, hWim]; exact min_le_right _ _) v1 v2 v3

end IGBlueprint.Lib.N79_1FedTsd
