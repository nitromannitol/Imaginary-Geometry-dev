import IGBlueprint.Lib.N60_4FinAsm
import IGBlueprint.Lib.N60_3FinRoo
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N59_1FinPar

/-!
# Node 65.1, `GeoStep`: a late comparison runs along the lap (`exists_reach`)

`d` is a fusion of side `σ`, `y₀` a real point of its cell. There is a comparison before the fusion whose front on the side `σ` passes the images of an interval of
real points around `y₀` in the order of the lap. Until it comes to the first of them it is in the open half-plane: in the cover, the end of the past is
visited once, and the walks of the band of a comparison run backwards on the past.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clocked exists_clocked)
open IGBlueprint.Lib.N59_1Fin (Param map_param part_param)
open IGBlueprint.Lib.N47_2Fin (Seen exists_seen)
open IGBlueprint.Lib.N60_3Fin (Along Late per yy arm)
open IGBlueprint.Lib.N60_4Fin (Lifted run_cont)
open IGBlueprint.Fusion (oldLap old rPlus rMinus oldBanks)

/-- **Two functions with the same curve** differ by a strict change of clock, when they are constant on no interval. -/
theorem same_curve {F J : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hJ : ContinuousOn J (Icc 0 1))
    (hnF : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, F c ≠ F a)
    (hnJ : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ c ∈ Icc a b, J c ≠ J a) (h : Curve.ofFun F = Curve.ofFun J) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ SurjOn φ (Icc 0 1) (Icc 0 1) ∧ φ 0 = 0 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, J (φ r) = F r := by
  obtain ⟨α, hα⟩ := exists_clocked hF
  obtain ⟨β, hβ⟩ := exists_clocked hJ
  have sα := hα.strict hnF
  have sβ := hβ.strict hnJ
  choose! γ hγ hγ' using fun x (hx : x ∈ Icc (0 : ℝ) 1) => hβ.surj hx
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hinv : ∀ x ∈ Icc (0 : ℝ) 1, γ (β x) = x := fun x hx => sβ.injOn (hγ _ (hβ.maps hx)) hx (hγ' _ (hβ.maps hx))
  refine ⟨fun r => γ (α r), fun r hr r' hr' hrr => ?_, fun r hr => hγ _ (hα.maps hr), fun x hx => ?_, ?_, fun r hr => ?_⟩
  · rw [← sβ.lt_iff_lt (hγ _ (hα.maps hr)) (hγ _ (hα.maps hr')), hγ' _ (hα.maps hr), hγ' _ (hα.maps hr')]
    exact sα hr hr' hrr
  · obtain ⟨r, hr, e⟩ := hα.surj (hβ.maps hx)
    exact ⟨r, hr, by simp only [e]; exact hinv x hx⟩
  · show γ (α 0) = 0
    rw [hα.zero]; have := hinv 0 i0; rwa [hβ.zero] at this
  · have h1 := hβ.run _ (hγ _ (hα.maps hr))
    rw [hγ' _ (hα.maps hr), ← h, hα.run r hr] at h1
    exact h1.symm

theorem along_map {A B : Curve} {f : ℝ → Sph} {S : Set ℝ} {Ψ : SphereMap} {α : ℝ → ℝ} (hA : A.Simple) (hα : Seen A B Ψ α) (h : Along A f S) :
    Along B (Ψ ∘ f) S := by
  obtain ⟨τ, hτ, hm⟩ := h.time
  refine N60_3Fin.along_of (hα.simple.2 hA) (τ := α ∘ τ) (fun t ht => ⟨hα.mem (hτ t ht).1, ?_⟩) fun t ht t' ht' htt =>
    hα.mono (hτ t ht).1 (hτ t' ht').1 (hm ht ht' htt)
  show B.run (α (τ t)) = Ψ (f t)
  rw [hα.run _ (hτ t ht).1, (hτ t ht).2]

theorem along_reclock {A : Curve} {f : ℝ → Sph} {S P : Set ℝ} (h : Along A f S) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ P) (hm : MapsTo φ P S) {g : ℝ → Sph}
    (hg : ∀ r ∈ P, g r = f (φ r)) : Along A g P :=
  ⟨fun t ht => by rw [hg t ht]; exact h.1 _ (hm ht), fun t ht t' ht' htt v hv v' hv' e e' =>
    h.2 _ (hm ht) _ (hm ht') (hφ ht ht' htt) v hv v' hv' (e.trans (hg t ht)) (e'.trans (hg t' ht'))⟩

/-- **The front of the comparison `c` runs along the lap** from `y₁` to a little after `y₀`, and is in the open half-plane before. -/
structure Reach (d : Fusion) (c : Candidate) (σ : Side) (y₀ y₁ : ℝ) (τ : ℝ → ℝ) : Prop where
  late : ∃ t, Late d c t
  early : 0 < σ.sign * (y₁ - y₀)
  run : ∀ y, σ.sign * (y - y₁) ≤ 0 → τ y ∈ Icc (0 : ℝ) 1 ∧ (c.front d.K d.w d.g σ).run (τ y) = exchange (Fusion.chart d (realPt y))
  anti : ∀ y y', σ.sign * (y - y') < 0 → σ.sign * (y' - y₁) ≤ 0 → τ y' < τ y
  free : ∀ t ∈ Icc 0 (τ y₁), (c.front d.K d.w d.g σ).run t ∈ half

variable {d : Fusion} {σ : Side} {I T : Curve}

/-- **The points of a walk before a given point are visited later by the path.** -/
theorem back_later {X W : Curve} {ω : ℝ} (hW : W.Simple) (hb : BackwardsOn X W) {Y : Curve} {χ : ℝ} (hχ : χ ∈ Icc (0 : ℝ) 1) (hX : X = Y.part 0 χ)
    {p a : ℝ} (ha : 0 ≤ a) (hap : a ≤ p) (hp : p ≤ 1) (hω : W.run p ∉ Y.run '' Icc 0 ω) :
    ∃ x ∈ Icc ω 1, 0 ≤ x ∧ Y.run x = W.run a := by
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hap.trans hp⟩
  have hpI : p ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hap, hp⟩
  have hm : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → W.run t ∈ W.trace := fun ht => mem_image_of_mem _ ht
  have hft : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → W.firstTime {W.run t} = t := fun {t} ht =>
    hW (N4_1.firstTime_mem W _) ht (N47_2Fin.first_run (hm ht))
  have h1 : X.precedes (W.run p) (W.run a) :=
    (hb.2 _ (hm haI) _ (hm hpI)).1 ⟨hm haI, hm hpI, by rw [hft haI, hft hpI]; exact hap⟩
  obtain ⟨κ, hκ⟩ := exists_clocked (F := fun s => Y.run (0 + (χ - 0) * s)) ((run_cont Y).comp (by fun_prop)).continuousOn
  have hX' : X = Curve.ofFun fun s => Y.run (0 + (χ - 0) * s) := hX
  obtain ⟨x, hx, hxa⟩ := h1.2.1
  rw [hX'] at hxa
  obtain ⟨r, hr, rfl⟩ := hκ.surj hx
  rw [hκ.run r hr] at hxa
  have hr1 : 0 + (χ - 0) * r ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hχ.1], by nlinarith [hr.1, hr.2, hχ.1, hχ.2]⟩
  refine ⟨_, ⟨le_of_not_gt fun hlt => hω ?_, hr1.2⟩, hr1.1, hxa⟩
  have h2 : X.firstTime {W.run p} ≤ κ r := h1.2.2.trans (N4_1.firstTime_le hx (by
    rw [hX']; show Curve.run _ _ = _; rw [hκ.run r hr]; exact hxa))
  have h3 := N47_2Fin.first_run h1.1
  obtain ⟨r', hr', e⟩ := hκ.surj (N4_1.firstTime_mem X {W.run p})
  rw [← e] at h2 h3
  rw [hX', hκ.run r' hr'] at h3
  rcases le_total r' r with h4 | h4
  · exact ⟨_, ⟨by nlinarith [hr'.1, hχ.1], by nlinarith [hχ.1]⟩, h3⟩
  · have h5 : κ r' = κ r := le_antisymm h2 (hκ.mono hr hr' h4)
    refine ⟨_, ⟨hr1.1, hlt.le⟩, ?_⟩
    rw [← h3, ← hκ.run r hr, ← hκ.run r' hr', h5]

/-- The function of the lap is constant on no interval. -/
theorem no_rest {F : ℝ → Sph} (h : InjOn F (Ioo 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) : ∃ c ∈ Icc a b, F c ≠ F a := by
  obtain ⟨c, hc⟩ := exists_between hab
  obtain ⟨c', hc'⟩ := exists_between hc.1
  by_cases h1 : F c = F a
  · refine ⟨c', ⟨hc'.1.le, (hc'.2.trans hc.2).le⟩, fun h2 => hc'.2.ne (h ?_ ?_ (h2.trans h1.symm))⟩
    · exact ⟨ha.trans_lt hc'.1, (hc'.2.trans hc.2).trans_le hb⟩
    · exact ⟨ha.trans_lt hc.1, hc.2.trans_le hb⟩
  · exact ⟨c, ⟨hc.1.le, hc.2.le⟩, h1⟩

/-- **A point of the lap close to its first end**: `s` in the clock of the perimeter, `v` in the clock of the lifted lap, `v'` in the clock of the bank. -/
theorem lap_point (hG : N60_4Fin.Good d) (hL : oldLap d σ I T) (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish)
    {C : Set Sph} (hC : IsClosed C) (h0 : rPlus d ∉ C) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ s ∈ Ioo 0 t, ∃ v' ∈ Ioo (0 : ℝ) 1, (oldBanks d σ).run v' ∉ C ∧
      ∃ ϕ : ℝ → Sph, Along ((oldBanks d σ).part v' 1) ϕ (Ico s 1) ∧ ϕ s = (oldBanks d σ).run v' ∧ ∀ r ∈ Ico s 1, coverIn d.u (ϕ r) = per d σ r := by
  obtain ⟨E, κE, L⟩ := N60_4Fin.exists_lg hG.fused
  obtain ⟨hZ, hP, i1, i2, t1, t2, hIP, hbk, hIs, -⟩ := hL
  have hends := hZ.2.2.1 σ
  set A := oldBanks d σ with hA
  have hAs : A.Simple := (hZ.2.1.1.1 σ).1
  have hAo : A.trace ⊆ (old d).trace := (show (oldBanks d σ).trace ⊆ (oldBanks d).rim by
    cases σ; exacts [subset_union_left, subset_union_right]).trans (N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hZ.2.1.1))
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the lap is the beginning of the bank
  obtain ⟨θ, hθ, j1, j2⟩ := N60_4Fin.join_split (X := I) (Y := T) (by rw [i2, t1])
  rw [← hbk] at j1 j2
  have hI01 : I.run 0 ≠ I.run 1 := fun e => zero_ne_one (hIs z0 z1 e)
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 fun e => hI01 (by
    rw [← j1, ← e]
    show (A.part 0 0).start = (A.part 0 0).finish
    rw [N47_3Fin.run_part_zero, N47_3Fin.run_part_one])
  obtain ⟨ρ, hρ⟩ := part_param hAs le_rfl hθ0 hθ.2
  rw [j1] at hρ
  have hρI : ∀ i ∈ Icc (0 : ℝ) 1, ρ i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨hρ.zero ▸ hρ.mono.monotoneOn z0 hi hi.1, (hρ.one ▸ hρ.mono.monotoneOn hi z1 hi.2).trans hθ.2⟩
  have hIA : Along A I.run (Icc 0 1) := N60_3Fin.along_of hAs (τ := ρ) (fun i hi => ⟨hρI i hi, hρ.run i hi⟩) hρ.mono
  -- the points of the lap after the start are in the past before its end
  have hold : ∀ v ∈ Ioc (0 : ℝ) 1, A.run v ∈ (old d).run '' Ico 0 1 := fun v hv => by
    obtain ⟨x, hx, e⟩ := hAo ⟨v, ⟨hv.1.le, hv.2⟩, rfl⟩
    refine ⟨x, ⟨hx.1, lt_of_le_of_ne hx.2 fun h1 => hv.1.ne' (hAs ⟨hv.1.le, hv.2⟩ z0 ?_)⟩, e⟩
    rw [← e, h1]; exact hends.1.symm
  have hIN : ∀ i ∈ Ioc (0 : ℝ) 1, I.run i ∈ (old d).run '' Ico 0 1 := fun i hi => by
    rw [← hρ.run i ⟨hi.1.le, hi.2⟩]
    refine hold _ ⟨?_, (hρI i ⟨hi.1.le, hi.2⟩).2⟩
    rw [← hρ.zero]; exact hρ.mono z0 ⟨hi.1.le, hi.2⟩ hi.1
  have hinj := L.cover_inj hG.fused
  have hJi : InjOn (coverIn d.u ∘ I.run) (Ioo 0 1) := fun i hi i' hi' e =>
    hIs ⟨hi.1.le, hi.2.le⟩ ⟨hi'.1.le, hi'.2.le⟩ (hinj (hIN i ⟨hi.1, hi.2.le⟩) (hIN i' ⟨hi'.1, hi'.2.le⟩) e)
  have hcA : ContinuousOn (coverIn d.u) A.trace := hZ.2.2.2.mono (N47_2Fin.walk_closed σ)
  have hJc : ContinuousOn (coverIn d.u ∘ I.run) (Icc 0 1) := hcA.comp (run_cont I).continuousOn fun i hi =>
    hρ.run i hi ▸ mem_image_of_mem _ (hρI i hi)
  have hPi : InjOn (per d σ) (Ioo 0 1) := fun p hp q hq e => N60_3Fin.per_inj σ hr
    (fun x y h => N7_3Fin.realPt_inj (hP.2.2.1 (N7_3Fin.realPt_mem x) (N7_3Fin.realPt_mem y) h)) ⟨hp.1.le, hp.2⟩ ⟨hq.1.le, hq.2⟩ e
  obtain ⟨φ, f1, f2, f3, f4, f5⟩ := same_curve (N60_3Fin.per_cont hG.fused' σ) hJc (fun _ _ => no_rest hPi) (fun _ _ => no_rest hJi)
    (show N60_4Fin.perimeter d σ = I.map (coverIn d.u) from hIP.symm)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hφt : 0 < φ t := f4 ▸ f1 z0 htI ht.1
  -- the point
  have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), v < φ t ∧ I.run v ∉ C := by
    refine ((gt_mem_nhds hφt).filter_mono nhdsWithin_le_nhds).and ?_
    refine ((run_cont I).continuousAt.eventually (hC.isOpen_compl.mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    show I.start ∉ C; rw [i1]; exact h0
  obtain ⟨v, ⟨hv1, hvC⟩, hv0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hvI : v ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hv0, hv1.le.trans (f2 htI).2⟩
  obtain ⟨s, hs, rfl⟩ := f3 hvI
  have hst : s < t := (f1.lt_iff_lt hs htI).1 hv1
  have hs0 : 0 < s := (f1.lt_iff_lt z0 hs).1 (by rw [f4]; exact hv0)
  have hφs : φ s ∈ Icc (0 : ℝ) 1 := f2 hs
  have hv' : ρ (φ s) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rw [← hρ.zero]; exact hρ.mono z0 hφs hv0
    · exact lt_of_lt_of_le (hρ.one ▸ hρ.mono hφs z1 (hv1.trans_le (f2 htI).2)) hθ.2
  have hsub : Ico s 1 ⊆ Icc 0 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.le⟩
  refine ⟨s, ⟨hs0, hst⟩, ρ (φ s), hv', by rw [hρ.run _ hφs]; exact hvC, I.run ∘ φ, ?_, (hρ.run _ hφs).symm, fun r hr => f5 r (hsub hr)⟩
  have h1 : Along (A.part (ρ (φ s)) 1) I.run (Icc (φ s) 1) := by
    refine N60_3Fin.Along.to_tail hAs ⟨hv'.1.le, hv'.2⟩ (hIA.mono (Icc_subset_Icc_left hφs.1)) fun i hi x hx e => ?_
    have hi' : i ∈ Icc (0 : ℝ) 1 := ⟨hφs.1.trans hi.1, hi.2⟩
    rw [hAs hx (hρI i hi') (e.trans (hρ.run i hi').symm)]
    exact hρ.mono.monotoneOn hφs hi' hi.1
  exact along_reclock h1 (f1.mono hsub) (fun r hr => ⟨f1.monotoneOn hs (hsub hr) hr.1, (f2 (hsub hr)).2⟩) fun r _ => rfl

theorem lift_cont (hG : N60_4Fin.Good d) {x : Sph} (hx : x ∈ (old d).trace) : ContinuousAt (coverIn d.u) x := by
  obtain ⟨E, κE, L⟩ := N60_4Fin.exists_lg hG.fused
  exact N60_4Fin.coverIn_cont hG.fused.pos fun e => L.old_ne hG.fused (e ▸ hx)

/-- **A late comparison runs along the lap.** -/
theorem exists_reach (hG : N60_4Fin.Good d) (hL : oldLap d σ I T) (hr : ∀ x : ℝ, Fusion.chart d (realPt x) ≠ (Fusion.past d).finish)
    (hfin : (Fusion.past d).finish ∈ half) {B : Set Candidate}
    (hlate : ∀ t₀ < Fusion.time d, ∃ t ∈ Ioo t₀ (Fusion.time d), ∃ c ∈ B, N47_2Fin.represents c d.K d.w d.u d.g t ∧ Late d c t) (y₀ : ℝ) :
    ∃ c ∈ B, N60_1Fin.before d c ∧ ∃ y₁ τ, Reach d c σ y₀ y₁ τ := by
  obtain ⟨E, κE, L⟩ := N60_4Fin.exists_lg hG.fused
  have hZ := hL.1
  have hturn := hG.turn
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have holdc : ContinuousOn (coverIn d.u) (old d).trace := fun x hx => (lift_cont hG hx).continuousWithinAt
  have hend : coverIn d.u (rPlus d) = (Fusion.past d).finish := by
    rw [← hturn.2.1]; exact (N7_4Fin.map_facts' holdc).2.1.symm
  -- the last piece of the past is in the open half-plane
  have hev : ∀ᶠ x in 𝓝 (1 : ℝ), coverIn d.u ((old d).run x) ∈ half := by
    refine ((run_cont (old d)).continuousAt (x := 1)).eventually ((lift_cont hG (N15_8Fin.finish_mem (old d))).eventually ?_)
    exact N60_3Fin.half_open.mem_nhds (hend ▸ hfin)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ω := 1 - min (ε / 2) 1 with hω
  have hm0 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have hω1 : ω < 1 := by linarith
  have hhalf : ∀ x ∈ Icc ω 1, coverIn d.u ((old d).run x) ∈ half := fun x hx => hball (by
    rw [Real.dist_eq, abs_lt]; have := min_le_left (ε / 2) 1; constructor <;> linarith [hx.1, hx.2])
  have hω0 : 0 ≤ ω := by have := min_le_right (ε / 2) 1; linarith
  set C := (old d).run '' Icc 0 ω with hC
  have hCc : IsClosed C := (isCompact_Icc.image (run_cont _)).isClosed
  have h0C : rPlus d ∉ C := by
    rintro ⟨x, hx, e⟩
    have h1 : x ∈ (old d).times (rPlus d) := ⟨⟨hx.1, hx.2.trans hω1.le⟩, e⟩
    rw [hturn.2.2.2.2.2.1] at h1
    have h2 := hx.2
    rw [show x = 1 from h1] at h2; linarith
  -- the point of the lap before `y₀`
  obtain ⟨t, ht, hty⟩ := N60_3Fin.yy_surj σ (y₀ + σ.sign)
  obtain ⟨s, hs, v', hv', hvC, ϕ, hϕ, hϕs, hϕr⟩ := lap_point hG hL hr hCc h0C ht
  obtain ⟨t₀, ht₀, hband⟩ := N60_4Fin.late_band hG hZ σ hv'
  obtain ⟨t', ht', c, hcB, hrep, hc⟩ := hlate t₀ ht₀
  obtain ⟨W, hW⟩ := N60_4Fin.lifted hG.fused hc
  obtain ⟨⟨p, hp, hpe⟩, -⟩ := hband t' ht' c W hrep hW
  obtain ⟨χ, S⟩ := N60_4Fin.stopStep d hG.fused
  have hχI : χ t' ∈ Icc (0 : ℝ) 1 := ⟨S.zero ▸ S.mono (zero_le (a := t')), (S.lt t' hc.lt).le⟩
  have hWs : (W σ).Simple := (hW.enc.1.1 σ).1
  have hWo : (W σ).trace ⊆ (old d).run '' Ico 0 1 := (N60_4Fin.lifted_walk S hc.lt.le hW σ).trans
    (image_mono fun x hx => ⟨hx.1, hx.2.trans_lt (S.lt t' hc.lt)⟩)
  have hWo' : (W σ).trace ⊆ (old d).trace := hWo.trans (image_mono Ico_subset_Icc_self)
  have hWi : InjOn (coverIn d.u) (W σ).trace := (L.cover_inj hG.fused).mono hWo
  have hWc : ContinuousOn (coverIn d.u) (W σ).trace := holdc.mono hWo'
  have hexc := N47_2Fin.turn_exchange
  -- the clock of the front
  obtain ⟨α, hα⟩ := exists_seen (c := W σ) (Φ := exchange ∘ coverIn d.u) (hexc.cont.comp_continuousOn hWc) (hexc.inj.comp_injOn hWi)
  have hfr : (W σ).map (exchange ∘ coverIn d.u) = c.front d.K d.w d.g σ := by
    rw [N60_3Fin.front_arm, show arm d c σ = (W σ).map (coverIn d.u) from hW.arm σ,
      N60_4Fin.map_comp hWc hexc.cont.continuousOn]
  rw [hfr] at hα
  have hvs : (oldBanks d σ).run v' = (W σ).run p := by
    have h1 : ((oldBanks d σ).part v' 1).start = ((W σ).part p 1).start := by rw [hpe]
    rwa [N47_3Fin.run_part_zero, N47_3Fin.run_part_zero] at h1
  have hAs : (oldBanks d σ).Simple := (hZ.2.1.1.1 σ).1
  have hp1 : p < 1 := lt_of_le_of_ne hp.2 fun e => hv'.2.ne (hAs ⟨hv'.1.le, hv'.2.le⟩ z1 (by
    have h1 : ((oldBanks d σ).part v' 1).finish = ((W σ).part p 1).finish := by rw [hpe]
    rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h1
    rw [hvs, e, h1]))
  rw [← hpe] at hϕ
  have h1 := along_map hWs hα (hϕ.of_tail hWs ⟨hp.1, hp1⟩)
  obtain ⟨T', hT, hTm⟩ := h1.time
  have hsS : s ∈ Ico s 1 := ⟨le_rfl, hs.2.trans ht.2⟩
  have hTs : T' s = α p := by
    refine (hα.simple.2 hWs) (hT s hsS).1 (hα.mem hp) ((hT s hsS).2.trans ?_)
    rw [hα.run p hp, ← hvs, ← hϕs]; rfl
  -- the real points
  choose r hr' hyr using N60_3Fin.yy_surj σ
  have hσ2 : σ.sign * σ.sign = 1 := by cases σ <;> norm_num [Side.sign]
  have hmono : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → (a < b ↔ σ.sign * yy σ b < σ.sign * yy σ a) := by
    have key : ∀ x, σ.sign * yy σ x = - Real.tan (π * (x - 1/2)) := fun x => by
      unfold yy; rw [← mul_assoc, mul_neg, hσ2]; ring
    intro a b ha hb
    rw [key, key, neg_lt_neg_iff]
    refine ⟨fun h => N60_3Fin.tan_mono ha hb h, fun h => ?_⟩
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · rw [e] at h; exact lt_irrefl _ h
    · exact lt_asymm h (N60_3Fin.tan_mono hb ha e)
  have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
  have hrs : ∀ y, σ.sign * (y - yy σ s) ≤ 0 → r y ∈ Ico s 1 := fun y hy => by
    refine ⟨le_of_not_gt fun h => ?_, (hr' y).2⟩
    have := (hmono (hr' y) hs1).1 h
    rw [hyr] at this; linarith [mul_sub σ.sign y (yy σ s)]
  refine ⟨c, hcB, ⟨t', hc.lt, hrep⟩, yy σ s, fun y => T' (r y), ⟨t', hc⟩, ?_, fun y hy => ?_, fun y y' h h' => ?_, ?_⟩
  · have := (hmono hs1 ht).1 hs.2
    rw [hty, mul_add, hσ2] at this
    rw [mul_sub]; linarith
  · have h2 := hrs y hy
    refine ⟨(hT _ h2).1, (hT _ h2).2.trans ?_⟩
    show exchange (coverIn d.u (ϕ (r y))) = _
    rw [hϕr _ h2, N60_3Fin.per_in (hr' y), hyr]
  · have h3 : σ.sign * (y - yy σ s) ≤ 0 := by nlinarith [mul_sub σ.sign y y', mul_sub σ.sign y' (yy σ s), mul_sub σ.sign y (yy σ s)]
    refine hTm (hrs y' h') (hrs y h3) ((hmono (hr' y') (hr' y)).2 ?_)
    rw [hyr, hyr]; linarith [mul_sub σ.sign y y']
  · have hrs' : r (yy σ s) = s := N60_3Fin.yy_inj σ (hr' _) hs1 (hyr _)
    intro x hx
    simp only [hrs', hTs] at hx
    obtain ⟨a, ha, rfl⟩ := hα.surj ⟨hx.1, hx.2.trans (hα.mem hp).2⟩
    have hap : a ≤ p := (hα.mono.le_iff_le ha hp).1 hx.2
    obtain ⟨b, hb, -, hbe⟩ := back_later hWs (hW.enc.1.2.2.2.2.2.2.1 σ) hχI (S.stop t' hc.lt.le) ha.1 hap hp.2 (ω := ω) (hvs ▸ hvC)
    rw [hα.run a ha]
    show exchange (coverIn d.u ((W σ).run a)) ∈ half
    rw [← hbe]
    exact hexc.maps (hhalf b hb)

end IGBlueprint.Lib.N65_1Fin
