import IGBlueprint.Lib.N65_3FinTai
import IGBlueprint.Lib.N64_4FinCrv
import IGBlueprint.Lib.N64_2FinRef
import IGBlueprint.Lib.StrongMarkovRestart
import IGBlueprint.Lib.N48_3FinClk
import IGBlueprint.Lib.N7_4FinC

/-!
# Node 50.2, `TailStep`: the curve which runs along a stem and then along the common tail of the banks

`glue A R`: the stem `A`, then the curve `R` from its first point on the shore. `glue_spec`: if the stem `A` has a common tail with the beginning of a bank `Y`
up to the shore, and `R` is a tail of `Y`, then the glued curve and `Y` have a common tail and a common piece in the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin.TailE

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont part_start part_finish part_tr join_adj join_split part_all)
open IGBlueprint.Lib.N65_3Fin (sub_clock)
open IGBlueprint.Lib.N64_4Fin (firstTime_mem firstTime_le firstTime_run)

/-- The stem, then the tail from the shore. -/
def glue (A R : Curve) : Curve := A.join (R.part (R.firstTime (frontier half)) 1)

variable {A B R X Y : Curve} {W : Set Sph}

theorem part_part (c : Curve) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (c.part 0 σ).part a b = c.part (σ * a) (σ * b) := by
  refine N1_2.ofFun_congr fun s hs => ?_
  have h1 : a + (b - a) * s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [mul_nonneg hs.1 hb.1, mul_nonneg (sub_nonneg.2 hs.2) ha.1]
    · nlinarith [mul_le_mul_of_nonneg_left hb.2 hs.1, mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.2 hs.2)]
  rw [N48_3Fin.part_run c hσ h1]
  congr 1; ring

theorem not_front {x : Sph} (h : x ∈ half) : x ∉ frontier half := fun h' => by
  rw [N17_2Far.isOpen_half.frontier_eq] at h'; exact h'.2 h

/-- The tail of `Y` from the shore is the tail of each earlier tail from the shore. -/
theorem shore_tail {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (h : Y.part q 1 = R) (hin : (Y.part 0 q).trace ⊆ half) (hf : Y.finish = pole) :
    q < Y.firstTime (frontier half) ∧ Y.run (Y.firstTime (frontier half)) ∈ frontier half ∧
      R.part (R.firstTime (frontier half)) 1 = Y.part (Y.firstTime (frontier half)) 1 := by
  set F := frontier half
  have hF : IsClosed F := isClosed_frontier
  have h1 : Y.run 1 ∈ F := by rw [show Y.run 1 = pole from hf]; exact N64_2Fin.pole_frontier
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτ := firstTime_run hF i1 h1
  have mτ := firstTime_mem Y F
  set τ := Y.firstTime F
  have hqτ : q < τ := by
    by_contra hcon
    have h2 : Y.run τ ∈ (Y.part 0 q).trace := by
      rw [part_tr Y le_rfl hq.1.le hq.2.le]; exact ⟨τ, ⟨mτ.1, not_lt.1 hcon⟩, rfl⟩
    exact not_front (hin h2) hτ
  refine ⟨hqτ, hτ, ?_⟩
  obtain ⟨κ, k0, k1, ks, km, kmo, hk⟩ := sub_clock Y q 1
  rw [h] at hk
  have hd : 0 < 1 - q := by linarith [hq.2]
  have hrun : ∀ a ∈ Icc (0 : ℝ) 1, R.run (κ a) = Y.run (q + (1 - q) * a) := fun a ha => by
    have := congrArg Curve.start (hk a 1 ha.1 ha.2 le_rfl)
    rwa [part_start, part_start] at this
  set a := (τ - q) / (1 - q)
  have ha : a ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith [mτ.2])⟩
  have hqa : q + (1 - q) * a = τ := by rw [mul_div_cancel₀ _ hd.ne']; ring
  have g1 : R.run (κ a) ∈ F := by rw [hrun a ha, hqa]; exact hτ
  have g2 := firstTime_le (km ha) g1
  have g3 := firstTime_run hF (km ha) g1
  obtain ⟨a', ha', e⟩ := ks (firstTime_mem R F)
  rw [← e, hrun a' ha'] at g3
  have g4 : τ ≤ q + (1 - q) * a' := firstTime_le ⟨by nlinarith [hq.1, ha'.1], by nlinarith [ha'.2]⟩ g3
  -- the two tails
  have g5 : a ≤ a' := by
    rw [← hqa] at g4
    exact le_of_mul_le_mul_left (by linarith) hd
  have g6 : R.part (κ a) 1 = Y.part τ 1 := by
    have := hk a 1 ha.1 ha.2 le_rfl
    rw [k1, hqa] at this
    rw [this]; congr 1; ring
  have g7 : R.part (κ a') 1 = Y.part (q + (1 - q) * a') 1 := by
    have := hk a' 1 ha'.1 ha'.2 le_rfl
    rw [k1] at this
    rw [this]; congr 1; ring
  rw [← e] at g2 ⊢
  have g8 : κ a ≤ κ a' := kmo ha ha' g5
  rw [le_antisymm g2 g8, g6]

/-- **The glued curve.** -/
theorem glue_spec {pA qB q₀ : ℝ} (hA0 : A.start ∈ half) (hA1 : A.finish ∈ frontier half) (hAo : A.openTrace ⊆ half) (hB : Y.through (frontier half) = B)
    (hp : pA ∈ Ioo (0 : ℝ) 1) (hq : qB ∈ Ioo (0 : ℝ) 1) (hAB : A.part pA 1 = B.part qB 1) (hW : W ⊆ half) (hAW : (A.part 0 pA).trace ⊆ W)
    (hBW : (B.part 0 qB).trace ⊆ W) (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hR : Y.part q₀ 1 = R) (hin : (Y.part 0 q₀).trace ⊆ half) (hf : Y.finish = pole)
    {E : SphereMap} (hE : ContinuousOn E W) {O : Set Sph} (hO : E '' W ⊆ O) :
    let X := glue A R
    X.start = A.start ∧ X.finish = pole ∧ X.through (frontier half) = A ∧
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ q ∈ Ioo (0 : ℝ) 1,
      (X.part 0 p).trace ⊆ half ∧ (Y.part 0 q).trace ⊆ half ∧
      ((X.part 0 p).map E).trace ⊆ O ∧ ((Y.part 0 q).map E).trace ⊆ O ∧
      A.after (X.part 0 p) = B.after (Y.part 0 q) ∧
      X.part p 1 = Y.part q 1 ∧
      ∃ r ∈ Ioo p 1, ∃ t ∈ Ioo q 1,
        (X.part p r).Nontrivial ∧ (X.part p r).trace ⊆ half ∧ X.part p r = Y.part q t := by
  intro X
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hF : IsClosed (frontier half) := isClosed_frontier
  obtain ⟨hqτ, hτ, hT⟩ := shore_tail hq₀ hR hin hf
  have mτ := firstTime_mem Y (frontier half)
  change Y.part 0 (Y.firstTime (frontier half)) = B at hB
  set τ := Y.firstTime (frontier half)
  have hτ0 : 0 < τ := hq₀.1.trans hqτ
  have hX : X = A.join (Y.part τ 1) := by show A.join _ = _; rw [hT]
  have hBf : B.finish = Y.run τ := by rw [← hB, part_finish]
  have hAf : A.finish = Y.run τ := by
    have := congrArg Curve.finish hAB
    rw [part_finish, part_finish] at this
    exact this.trans hBf
  obtain ⟨θ, hθ, j1, j2⟩ := join_split (X := A) (Y := Y.part τ 1) (by rw [part_start]; exact hAf)
  rw [← hX] at j1 j2
  have hne : A.start ≠ A.finish := fun e => not_front (e ▸ hA0) hA1
  have rA : ∀ s ∈ Icc (0 : ℝ) 1, X.run (θ * s) = A.run s := fun s hs => by rw [← N48_3Fin.part_run X hθ hs, j1]
  have rB : ∀ s ∈ Icc (0 : ℝ) 1, Y.run (τ * s) = B.run s := fun s hs => by rw [← N48_3Fin.part_run Y mτ hs, hB]
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne hθ.1 fun e => hne ?_
    have h0 := rA 0 i0
    have h1 := rA 1 i1
    rw [← e, zero_mul] at h0 h1
    exact h0.symm.trans h1
  have hAin : ∀ s ∈ Ico (0 : ℝ) 1, A.run s ∈ half := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; exact hA0
    · exact hAo ⟨s, ⟨h, hs.2⟩, rfl⟩
  have hXin : ∀ r, 0 ≤ r → r < θ → X.run r ∈ half := fun r h1 h2 => by
    have h3 := rA (r / θ) ⟨div_nonneg h1 hθ0.le, (div_le_one hθ0).2 h2.le⟩
    rw [mul_div_cancel₀ _ hθ0.ne'] at h3
    rw [h3]; exact hAin _ ⟨div_nonneg h1 hθ0.le, (div_lt_one hθ0).2 h2⟩
  have hXθ : X.run θ ∈ frontier half := by
    have := rA 1 i1; rw [mul_one] at this; rw [this]; exact hA1
  have hft : X.firstTime (frontier half) = θ := by
    refine le_antisymm (firstTime_le hθ hXθ) (not_lt.1 fun h => ?_)
    exact not_front (hXin _ (firstTime_mem X _).1 h) (firstTime_run hF hθ hXθ)
  have hXs : X.start = A.start := by have := rA 0 i0; rwa [mul_zero] at this
  have hXf : X.finish = pole := by
    have := congrArg Curve.finish j2
    rw [part_finish, part_finish] at this
    exact this.trans hf
  have mpA : pA ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have mqB : qB ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq
  have eA : X.part 0 (θ * pA) = A.part 0 pA := by rw [← j1, part_part X hθ i0 mpA, mul_zero]
  have eB : Y.part 0 (τ * qB) = B.part 0 qB := by rw [← hB, part_part Y mτ i0 mqB, mul_zero]
  have eA' : X.part (θ * pA) θ = A.part pA 1 := by rw [← j1, part_part X hθ mpA i1, mul_one]
  have eB' : Y.part (τ * qB) τ = B.part qB 1 := by rw [← hB, part_part Y mτ mqB i1, mul_one]
  have hpθ : θ * pA < θ := by nlinarith [hp.2]
  have hqτ' : τ * qB < τ := by nlinarith [hq.2]
  have mp : θ * pA ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hθ0 hp.1, hpθ.trans_le hθ.2⟩
  have mq : τ * qB ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hτ0 hq.1, hqτ'.trans_le mτ.2⟩
  have tail : X.part (θ * pA) 1 = Y.part (τ * qB) 1 := by
    rw [← join_adj X hpθ.le hθ.2, ← join_adj Y hqτ'.le mτ.2, eA', eB', hAB, j2]
  have hmap : ∀ {c : Curve}, c.trace ⊆ W → (c.map E).trace ⊆ O := fun {c} hc => by
    rw [(N7_4Fin.map_facts' (hE.mono hc)).2.2]; exact (image_mono hc).trans hO
  have hB0 : B.start ∈ half := hW (hBW ⟨0, i0, by rw [show (B.part 0 qB).run 0 = B.run 0 from part_start B 0 qB]; rfl⟩)
  have hneB : B.start ≠ B.finish := fun e => not_front (e ▸ hB0) (hBf ▸ hτ)
  refine ⟨hXs, hXf, ?_, θ * pA, mp, τ * qB, mq, ?_, ?_, ?_, ?_, ?_, tail, ?_⟩
  · show X.part 0 (X.firstTime _) = A; rw [hft, j1]
  · rw [eA]; exact hAW.trans hW
  · rw [eB]; exact hBW.trans hW
  · rw [eA]; exact hmap hAW
  · rw [eB]; exact hmap hBW
  · rw [eA, eB, StrongMarkov.after_part (N1_1.Lc_pos_of_ne hne) mpA, StrongMarkov.after_part (N1_1.Lc_pos_of_ne hneB) mqB, hAB]
  -- a common piece
  set p := θ * pA
  set q := τ * qB
  obtain ⟨r, hr1, hr2, hr⟩ : ∃ r, p < r ∧ r < θ ∧ X.run r ≠ X.run p := by
    have h1 : X.run θ ≠ X.run p := fun e => not_front (hXin p mp.1.le hpθ) (e ▸ hXθ)
    have h2 : ∀ᶠ r in 𝓝[<] θ, X.run r ≠ X.run p :=
      ((run_cont X).continuousAt.eventually_ne h1).filter_mono nhdsWithin_le_nhds
    obtain ⟨r, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT hpθ)).exists
    exact ⟨r, h4.1, h4.2, h3⟩
  have hr3 : r < 1 := hr2.trans_le hθ.2
  obtain ⟨κ, k0, -, -, km, -, hk⟩ := sub_clock X p 1
  obtain ⟨κ', k0', -, ks', -, -, hk'⟩ := sub_clock Y q 1
  have hd : 0 < 1 - p := by linarith [mp.2]
  have ha : (r - p) / (1 - p) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  obtain ⟨a', ha', e⟩ := ks' (km ha)
  have h1 := hk 0 _ le_rfl ha.1 ha.2
  have h2 := hk' 0 a' le_rfl ha'.1 ha'.2
  rw [k0, mul_zero, add_zero, mul_div_cancel₀ _ hd.ne', add_sub_cancel] at h1
  rw [k0', mul_zero, add_zero, e, ← tail, h1] at h2
  have hXtr : (X.part p r).trace = X.run '' Icc p r := part_tr X mp.1.le hr1.le hr3.le
  have hsub : (X.part p r).trace ⊆ half := by
    rw [hXtr]; rintro _ ⟨s, hs, rfl⟩
    exact hXin s (mp.1.le.trans hs.1) (hs.2.trans_lt hr2)
  have hnt : (X.part p r).Nontrivial := by
    show (X.part p r).trace.Nontrivial
    rw [hXtr]
    exact ⟨_, ⟨p, ⟨le_rfl, hr1.le⟩, rfl⟩, _, ⟨r, ⟨hr1.le, le_rfl⟩, rfl⟩, hr.symm⟩
  have hdq : 0 < 1 - q := by linarith [mq.2]
  refine ⟨r, ⟨hr1, hr3⟩, q + (1 - q) * a', ⟨?_, ?_⟩, hnt, hsub, h2⟩
  · rcases ha'.1.eq_or_lt with h | h
    · exfalso
      rw [← h, mul_zero, add_zero] at h2
      have h3 : (X.part p r).trace.Nontrivial := hnt
      rw [h2, part_tr Y mq.1.le le_rfl mq.2.le, Icc_self, image_singleton] at h3
      exact not_nontrivial_singleton h3
    · nlinarith
  · rcases ha'.2.eq_or_lt with h | h
    · exfalso
      rw [h, mul_one, add_sub_cancel] at h2
      have h3 : pole ∈ (X.part p r).trace := by
        rw [h2, part_tr Y mq.1.le mq.2.le le_rfl]; exact ⟨1, ⟨mq.2.le, le_rfl⟩, hf⟩
      exact not_front (hsub h3) N64_2Fin.pole_frontier
    · nlinarith

end IGBlueprint.Lib.N50_2Fin.TailE
