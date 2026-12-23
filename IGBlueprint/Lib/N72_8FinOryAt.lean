import IGBlueprint.Lib.N72_8FinOryRds
import IGBlueprint.Lib.N72_8FinOryLft
import IGBlueprint.Lib.N72_8FinOryFrm
import IGBlueprint.Lib.N72_5FinTas
import IGBlueprint.Lib.N72_2FinAsm

/-!
# Node 72.8, `OldRay`: the old side in one frame

`old_front`: for one path. The tail of an old side is, seen in a frame, a tail of a walk of a late candidate; so it rides on a listed ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Ory

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (LiftAt Good T old)
open IGBlueprint.Lib.N72_5Fin (Chd sd tp WalkTests exists_sm)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen prefixStep rim_trace pre_of_ordered)
open IGBlueprint.Lib.N72_2Fin (time_pos part_trace trace_mono Whole)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)

local notation "𝕀" => unitInterval

variable {p : ConeProfile} {x : DiskPair} {e : N72_2Fin.Frame}

/-- The band of a candidate, seen from `i`. (ADAPTED COPY of lines of `N72_5Fin.Chd.band`.) -/
theorem chd_law {K : ℝ} {S : WalkTests} {v : Word} {g : HField} {d : Candidate} (h : Chd K S v g d) (hY : (graphPath K v g).trace ⊆ closure half) :
    ((sd d K v g).projected (roundIn Complex.I)).bandLaw K (((graphPath K v g).part 0 ((graphPath K v g).firstTime {tp d K v g})).map (roundIn Complex.I)) := by
  have ho := (h.band hY).1
  set X := graphPath K v g with hX
  obtain ⟨α, hα⟩ := N72_2Fin.seenH N72_2Fin.round X
  have ht := h.tp_on hY
  have hτ := N4_1.firstTime_mem X {tp d K v g}
  set τ := X.firstTime {tp d K v g} with hτd
  have hcut : N47_2Fin.cut d K v Complex.I g = (X.part 0 τ).map N72_2Fin.round := by
    show (N47_2Fin.boundary d K v Complex.I g).part 0 ((N47_2Fin.boundary d K v Complex.I g).firstTime _) = _
    rw [h.bd_eq hY, h.tip_eq, hα.first ht]
    have := hα.part ⟨le_rfl, zero_le_one⟩ hτ hτ.1
    rwa [hα.zero] at this
  have hsub : (X.part 0 τ).trace ⊆ closure half := (N30_1Subparts.trace_part_subset le_rfl hτ.1 hτ.2).trans hY
  have hA : d.banks K v Complex.I g = (sd d K v g).projected N72_2Fin.round := funext h.banks_eq
  have p1 := h.cmp.2.2.1
  rw [hA] at p1
  rw [show N47_2Fin.cut d K v Complex.I g = (X.part 0 τ).map N72_2Fin.round from hcut] at p1
  have hZs : ∀ s, (sd d K v g s).trace ⊆ closure half := fun s => (ho.2.2.2.2.2.2.1 s).1.trans hsub
  have hA' : (sd d K v g).projected N72_2Fin.round = (sd d K v g).projected (roundIn Complex.I) := funext fun s => (N72_2Fin.map_round (hZs s)).symm
  rwa [hA', ← N72_2Fin.map_round hsub] at p1

/-- A point over the open disc is in the open half-plane. -/
theorem half_of_disc {q : Sph} (h0 : q ≠ pt 0) (hd : coneProjection q ∈ disc) : q ∈ half := by
  rw [← cv_lg h0] at hd ⊢
  rw [N72_5Fin.cone_cv] at hd
  refine N72_5Fin.cv_open ?_
  have h1 := N72_2Fin.mem_disc.1 hd
  rwa [Complex.norm_exp, Real.exp_lt_one_iff] at h1

/-- **Late candidates on the chord of a frame** (ADAPTED COPY of `N72_2Fin.dense_part`, with candidates for comparisons). -/
theorem late_cand (h : Whole x.1) (hd : e.Good p) {X : Curve} (hXh : X.trace ⊆ closure half) {Q : Candidate → Prop} {τ' : Candidate → ℝ}
    (hdn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ d, Q d ∧ τ' d ∈ Ioo a b) {s t : ℝ≥0} (hst : s < t) {τ : ℝ} (hτ : τ ∈ 𝕀) (ha : x.1.arc t = (X.part 0 τ).map e.chart) :
    ∃ v ∈ Ioo s t, ∃ d, Q d ∧ x.1.arc v = (X.part 0 (τ' d)).map e.chart := by
  have hτ0 := time_pos h (lt_of_le_of_lt zero_le hst) hτ (hd.cont.mono hXh) (hd.inj.mono hXh) ha
  have hQ := part_trace hXh hτ
  obtain ⟨σ, hσ⟩ := exists_seen (hd.cont.mono hQ) (hd.inj.mono hQ)
  rw [← ha] at hσ
  obtain ⟨σ₀, hσ₀, key⟩ := prefixStep x.1 (x.1.arc t) 1 s t h ⟨zero_le_one, le_rfl⟩ (N1_1.part_zero_one _).symm hst
  obtain ⟨a, haI, rfl⟩ := hσ.surj ⟨hσ₀.1, hσ₀.2.le⟩
  have ha1 : a < 1 := haI.2.lt_of_ne fun e => by rw [e, hσ.one] at hσ₀; exact lt_irrefl _ hσ₀.2
  obtain ⟨d, hdQ, hρ⟩ := hdn (τ * a) τ (mul_nonneg hτ.1 haI.1) (mul_lt_of_lt_one_right hτ0 ha1) hτ.2
  set ρ := τ' d
  have hρ0 : 0 ≤ ρ := (mul_nonneg hτ.1 haI.1).trans hρ.1.le
  have hu : ρ / τ ∈ 𝕀 := ⟨div_nonneg hρ0 hτ.1, (div_le_one hτ0).2 hρ.2.le⟩
  have hau : a < ρ / τ := (lt_div_iff₀ hτ0).2 (by rw [mul_comm]; exact hρ.1)
  have hu1 : ρ / τ < 1 := (div_lt_one hτ0).2 hρ.2
  obtain ⟨v, hv, hve⟩ := key (σ (ρ/τ)) ⟨hσ.mono haI hu hau, by
    have := hσ.mono hu ⟨zero_le_one, le_rfl⟩ hu1
    rwa [hσ.one] at this⟩
  have h2 := hσ.part (a := 0) ⟨le_rfl, zero_le_one⟩ hu hu.1
  rw [hσ.zero, N1_1.part_part _ hτ hu, mul_div_cancel₀ _ hτ0.ne'] at h2
  exact ⟨v, hv, d, hdQ, hve.trans h2⟩

/-- **The old side in one frame.** Here `v` is a late time, and `d'` a candidate whose tip is the tip of the path at `v`. The old side is over the arc up to `v`, and rides on a listed ray. -/
theorem old_front (h : Good p x.1) (he : e.Good p) {ω : ℂ → ℝ} (hω : N72_2Fin.Fo.Ory.Wide p e ω) {Z : BankPair} (hZ : Z.encloses (old p x.1))
    {z : ℕ → ℂ} {s : Side} {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {t₀ v : ℝ≥0}
    (hlt : ∀ t ∈ Ioo t₀ (T p x.1), ∀ (X : Curve) (W : BankPair), LiftAt x.1 t X → W.encloses X → ((Z s).part (u/2) 1).suffixOf (W s)) (hv : v ∈ Ioo t₀ (T p x.1))
    (hO : (x.1.arc v).trace ⊆ e.O) (hfl : planarFill (x.1.arc v).trace ∩ disc ⊆ e.O) (hw : Whole x.1) {d' : Candidate}
    (hX : (graphPath p.K e.word (e.field x.2)).trace ⊆ closure half) (hc : Chd p.K (fun _ _ => univ) e.word (e.field x.2) d') (hr : Rds p.K z e.word (e.field x.2) d')
    (ha : x.1.arc v = ((graphPath p.K e.word (e.field x.2)).part 0 ((graphPath p.K e.word (e.field x.2)).firstTime {tp d' p.K e.word (e.field x.2)})).map e.chart)
    (hud : coneProjection ((Z s).run u) ∈ disc) :
    coneProjection ((Z s).run u) ∈ e.O ∧ (∃ i, Runs p e x s.θ (z i) (Z s) u) ∧ (Z s).run u ∈ half ∧
      (coverTurn (value ((Z s).run u))).im = ω (localCoord coneProjection (value ((Z s).run u))) := by
  set g := e.field x.2 with hg
  set X := graphPath p.K e.word g with hXd
  have hτ := N4_1.firstTime_mem X {tp d' p.K e.word g}
  have h00 : x.1.tip 0 = 1 := by
    have := N63_3Fin.tip_start (v := 1) h.sound.gen (by rw [N72_3Fin.arg_1]; exact h.sound.seed)
    rwa [N72_3Fin.arg_1, N72_3Fin.cis_0] at this
  have hf0 : pt 0 ∉ planarFill (x.1.arc v).trace := fun h3 => he.zero (hfl ⟨h3, 0, by show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1; simp, rfl⟩)
  obtain ⟨Y, W, a1, a2, a3, a4, a5, a6, -, a8⟩ := lift_band' he.chart he.mem (hc.band hX).1 (part_trace hX hτ) (chd_law hc hX) ha.symm
    (N72_3Fin.arc_one hw.tip_cont h00 v) hf0
  obtain ⟨σ, hσ⟩ := a8 s
  rw [← front_eq hc s] at hσ
  obtain ⟨a, haI, ea⟩ := hlt v hv Y W ⟨a1, a2, a3, a4⟩ a5
  have i0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  have hc2 : u/2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.1, hu.2]⟩
  have hAs := (hZ.1.1 s).1
  have hBs := (a5.1.1 s).1
  have ha1 : a ∈ Ico (0 : ℝ) 1 := ⟨haI.1, haI.2.lt_of_ne fun h1 => by
    rw [h1] at ea
    have h2 : (Z s).run (u/2) = (W s).run 1 := by rw [← N60_4Fin.part_start (Z s) (u/2) 1, ← ea, N60_4Fin.part_start]
    exact hc2.2.ne (hAs ⟨hc2.1, hc2.2.le⟩ i1 (h2.trans (((a5.1.1 s).2.2.trans a1).trans ((hZ.1.1 s).2.2.trans h.old_lift.start).symm)))⟩
  obtain ⟨κ, hκ⟩ := exists_sm hc2 ha1 (fun h1 => one_ne_zero (hAs i1 i0 h1)) (fun h1 => one_ne_zero (hBs i1 i0 h1)) ea.symm
  have hcI : u/2 ∈ Icc (u/2) 1 := ⟨le_rfl, hc2.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc (u/2) 1 := ⟨hc2.2.le, le_rfl⟩
  have huI : u ∈ Icc (u/2) 1 := ⟨by linarith [hu.1], hu.2.le⟩
  have hκI : ∀ r ∈ Icc (u/2) 1, κ r ∈ 𝕀 := fun r hr => ⟨haI.1.trans (by rw [← hκ.zero]; exact hκ.mono.monotoneOn hcI hr hr.1), by
    rw [← hκ.one]; exact hκ.mono.monotoneOn hr h1I hr.2⟩
  have hκu : κ u ∈ Ioo (0 : ℝ) 1 := ⟨haI.1.trans_lt (by rw [← hκ.zero]; exact hκ.mono hcI huI (by linarith [hu.1])), by
    rw [← hκ.one]; exact hκ.mono huI h1I hu.2⟩
  have hWY : (Z s).run u ∈ Y.trace := by
    rw [← hκ.run u huI]
    exact rim_trace (pre_of_ordered a5.1) (by cases s; exacts [Or.inl ⟨_, hκI u huI, rfl⟩, Or.inr ⟨_, hκI u huI, rfl⟩])
  have hYO : ∀ q ∈ Y.trace, coneProjection q ∈ e.O := fun q hq => hO (by
    rw [← a4]
    have hcc : ContinuousOn coneProjection Y.trace := fun q hq => by
      rw [show (coneProjection : SphereMap) = N72_3Fin.ng ∘ coverDisk Complex.I from funext N72_3Fin.cone_ng]
      exact (N72_3Fin.ng.continuous.continuousAt.comp (N60_4Fin.cover_cont _ fun h => a3 (h ▸ hq))).continuousWithinAt
    rw [(N7_4Fin.map_facts' hcc).2.2]; exact ⟨q, hq, rfl⟩)
  have hhalf : (Z s).run u ∈ half := half_of_disc (fun h => a3 (h ▸ hWY)) hud
  obtain ⟨P, hP, hPe⟩ := hhalf
  refine ⟨hYO _ hWY, ?_, ⟨P, hP, hPe⟩, ?_⟩
  · have hrun : ∀ r ∈ Icc (u/2) 1, (d'.front p.K e.word g s).run (σ (κ r)) = tof e ((Z s).run r) := fun r hr => by
      rw [hσ.run _ (hκI r hr), hκ.run r hr]; rfl
    have hσu : σ (κ u) ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hσ.zero]; exact hσ.mono i0 (Ioo_subset_Icc_self hκu) hκu.1, by
      rw [← hσ.one]; exact hσ.mono (Ioo_subset_Icc_self hκu) i1 hκu.2⟩
    have hin : (d'.front p.K e.word g s).run (σ (κ u)) ∈ half := by
      rw [hrun u huI]
      exact N47_2Fin.turn_exchange.maps (he.window.2.2 (by rw [he.inter]; exact ⟨hYO _ hWY, hud⟩))
    obtain ⟨i, τ, hτ', hG⟩ := (hr s).2 _ hσu hin
    refine ⟨i, τ, hτ', ?_⟩
    have hG' : Germ (fun r => value (tof e ((Z s).run r))) (fun r => value ((d'.front p.K e.word g s).run r)) u (σ (κ u)) := by
      have h3 : 0 < min (u/2) (1-u) := lt_min (by linarith [hu.1]) (by linarith [hu.2])
      have hsub : Icc (u - min (u/2) (1-u)) (u + min (u/2) (1-u)) ⊆ Icc (u/2) 1 := fun r hr =>
        ⟨by linarith [hr.1, min_le_left (u/2) (1-u)], by linarith [hr.2, min_le_right (u/2) (1-u)]⟩
      refine ⟨_, h3, fun r => σ (κ r), rfl, hσ.cont.comp_continuousOn (hκ.cont.mono hsub), fun r hr r' hr' hrr => ?_, fun r hr => ?_⟩
      · exact hσ.mono (hκI r (hsub hr)) (hκI r' (hsub hr')) (hκ.mono (hsub hr) (hsub hr') hrr)
      · exact congrArg value (hrun r (hsub hr))
    exact hG'.trans hG
  · rw [← hPe] at hWY ⊢
    exact arc_turn hω.cont hω.arg hω.one a1 a2 a3 hYO hP hWY

end IGBlueprint.Lib.N72_8Fin.Ory
