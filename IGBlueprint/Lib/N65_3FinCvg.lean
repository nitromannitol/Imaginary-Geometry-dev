import IGBlueprint.Lib.N65_3FinCvp
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N59_1FinInr

/-!
# Node 65.3: one listed ray follows a covered path

`cvd_germ`: at each inner time a covered simple path has the germ of a ray of the list. `stitch`: a path which has such a germ at each time of
`[s, T)` and stays in a compact set is followed by one ray of the list on the whole of `[s, T]`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N65_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (Co neg Fol LocArc)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N43_4Fin (Clock)
open IGBlueprint.Lib.N63_1Fin (Cvd)

theorem germ_comp {G E y : ℝ → ℂ} {χ : ℝ → ℝ} {p q t τ : ℝ} (ht : t ∈ Ioo p q) (hc : ContinuousOn χ (Icc p q)) (hm : StrictMonoOn χ (Icc p q))
    (he : ∀ r ∈ Icc p q, E (χ r) = G r) (h : Germ E y (χ t) τ) : Germ G y t τ := by
  obtain ⟨ε, hε, σ, h0, f1, f2, f3⟩ := h
  have hcat : ContinuousAt χ t := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have h1 : ∀ᶠ r in 𝓝 t, χ r ∈ Icc (χ t - ε) (χ t + ε) ∧ r ∈ Icc p q :=
    (hcat.eventually_mem (Icc_mem_nhds (by linarith) (by linarith))).and (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  rw [Real.ball_eq_Ioo] at h2
  have h3 : ∀ r ∈ Icc (t - δ / 2) (t + δ / 2), χ r ∈ Icc (χ t - ε) (χ t + ε) ∧ r ∈ Icc p q := fun r hr => h2 r ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨δ / 2, by linarith, σ ∘ χ, h0, f1.comp (hc.mono fun r hr => (h3 r hr).2) fun r hr => (h3 r hr).1,
    fun a ha b hb hab => f2 (h3 a ha).1 (h3 b hb).1 (hm (h3 a ha).2 (h3 b hb).2 hab), fun r hr => ?_⟩
  show y (σ (χ r)) = G r
  rw [f3 _ (h3 r hr).1, he r (h3 r hr).2]

/-- **A covered simple path has the germs of the rays.** -/
theorem cvd_germ {X : Curve} {Ψ : SphereMap} {ι : Type} {R : ι → Curve} (hcov : Cvd X Ψ R) (hX : X.Simple) {z : ℕ → ℂ} {γ : ℕ → Ray}
    (hz : ∀ i, z i ∈ H) (hf : ∀ i, N28_2Fin.Fine (around hWin (z i)) (γ i)) (hR : ∀ p, ∃ i m, (R p).Prefix (Ray.geometry hWin (z i) (γ i) m))
    {a b t₀ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (ht₀ : t₀ ∈ Ioo a b) (hin : ∀ t ∈ Ioo a b, X.run t ∈ half) (hΨ : ContinuousOn Ψ half)
    (hi : InjOn Ψ half) (hm : MapsTo Ψ half half) :
    ∃ i, ∃ τ ∈ Alive (around hWin (z i)) (γ i), Germ (fun t => value (Ψ (X.run t))) (N43_1Fin.pos hWin (z i) (γ i)) t₀ τ := by
  obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn ht₀.1
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hu1
  obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn ht₀.2
  have huv : (u : ℝ) < v := hu2.trans hv1
  have hd : (0 : ℝ) < v - u := by linarith
  obtain ⟨p, hp⟩ := hcov r u v (ha.trans_lt hr1) hr2 huv (hv2.trans_le hb) (by
    rintro _ ⟨t, ht, rfl⟩; exact hin t ⟨hr1.trans_le ht.1, ht.2.trans_lt hv2⟩)
  obtain ⟨i, m, q, hq, hqe⟩ := hR p
  rw [← hqe] at hp
  have hsub := N63_1Fin.subarc_part le_rfl hq.1 hq.2 hp
  obtain ⟨φ, cφ⟩ := N61_4Fin.part_clock X (show (0 : ℝ) ≤ u from (ha.trans_lt hu1).le) huv.le (hv2.le.trans hb)
  have hmem : ∀ x ∈ unitInterval, (u : ℝ) + (v - u) * x ∈ Icc (u : ℝ) v := fun x hx => N61_4Fin.lin_mem huv.le hx
  have hIo : ∀ x ∈ Icc (u : ℝ) v, x ∈ Ioo a b ∧ x ∈ unitInterval := fun x hx =>
    ⟨⟨hu1.trans_le hx.1, hx.2.trans_lt hv2⟩, (ha.trans_lt hu1).le.trans hx.1, hx.2.trans (hv2.le.trans hb)⟩
  have hφi : InjOn (fun x => X.run ((u : ℝ) + (v - u) * x)) unitInterval := fun x hx y hy e => by
    have h1 := hX (hIo _ (hmem x hx)).2 (hIo _ (hmem y hy)).2 e
    exact mul_left_cancel₀ hd.ne' (by linarith)
  have hφs := N59_1Fin.clock_strict cφ hφi
  set P := X.part u v with hP
  have hPs : P.Simple := cφ.simple hφi
  have hPh : ∀ y ∈ unitInterval, P.run y ∈ half := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := cφ.surj hy
    rw [cφ.run x hx]; exact hin _ (hIo _ (hmem x hx)).1
  set E := P.map Ψ with hE
  obtain ⟨ψ, cψ⟩ : ∃ ψ, Clock E (Ψ ∘ P.run) ψ := N61_4Fin.clock_all (hΨ.comp (N5_2Fin.continuousOn_run P) hPh)
  have hψi : InjOn (Ψ ∘ P.run) unitInterval := fun x hx y hy e => hPs hx hy (hi (hPh x hx) (hPh y hy) e)
  have hψs := N59_1Fin.clock_strict cψ hψi
  have hEs : E.Simple := cψ.simple hψi
  have hEh : E.trace ⊆ closure half := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := cψ.surj hy
    rw [cψ.run x hx]; exact subset_closure (hm (hPh x hx))
  obtain ⟨hβ, hg⟩ := N43_2Fin.trk_fine (hf i) m
  rw [hg] at hsub
  obtain ⟨r', hr', t', ht', heq⟩ := hsub
  have hrt : r' < t' := ht'.1.lt_of_ne fun e => by
    have h1 := cψ.simple hψi
    have h2 : ∀ y ∈ unitInterval, E.run y = hβ.crv.run r' := fun y hy => by
      obtain ⟨κ, cκ⟩ := N61_4Fin.part_clock hβ.crv hr'.1 ht'.1 ht'.2
      rw [heq] at cκ
      obtain ⟨x, hx, rfl⟩ := cκ.surj hy
      rw [cκ.run x hx, ← e]; simp
    exact zero_ne_one (hEs ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ((h2 0 ⟨le_rfl, zero_le_one⟩).trans (h2 1 ⟨zero_le_one, le_rfl⟩).symm))
  have hlow : Iic (Ray.endTime (around hWin (z i)) (γ i) m) ⊆ Alive (around hWin (z i)) (γ i) := fun t ht => ⟨m, ht⟩
  have hx₀ : (t₀ - u) / (v - u) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
  let χ : ℝ → ℝ := fun t => ψ (φ ((t - u) / (v - u)))
  have hlin : ∀ x ∈ Icc (u : ℝ) v, (x - u) / (v - u) ∈ unitInterval := fun x hx => ⟨div_nonneg (by linarith [hx.1]) hd.le, (div_le_one hd).2 (by linarith [hx.2])⟩
  have hlm : StrictMono fun x : ℝ => (x - u) / (v - u) := fun x y h => by
    show (x - u) / (v - u) < (y - u) / (v - u)
    exact div_lt_div_of_pos_right (by linarith) hd
  have hχ : StrictMonoOn χ (Icc (u : ℝ) v) := fun x hx y hy h =>
    hψs (cφ.mem (hlin x hx)) (cφ.mem (hlin y hy)) (hφs (hlin x hx) (hlin y hy) (hlm h))
  have hval : ∀ x ∈ Icc (u : ℝ) v, E.run (χ x) = Ψ (X.run x) := fun x hx => by
    show E.run (ψ _) = _
    rw [cψ.run _ (cφ.mem (hlin x hx))]
    show Ψ (P.run _) = _
    rw [cφ.run _ (hlin x hx)]
    show Ψ (X.run (u + (v - u) * ((x - u) / (v - u)))) = _
    rw [mul_div_cancel₀ _ hd.ne']; congr 2; ring
  have h0 : χ u = 0 := by show ψ (φ _) = 0; rw [sub_self, zero_div, cφ.zero, cψ.zero]
  have h1 : χ v = 1 := by show ψ (φ _) = 1; rw [div_self hd.ne', cφ.one, cψ.one]
  have hχ₀ : χ t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← h0]; exact hχ ⟨le_rfl, huv.le⟩ ⟨hu2.le, hv1.le⟩ hu2, by rw [← h1]; exact hχ ⟨hu2.le, hv1.le⟩ ⟨huv.le, le_rfl⟩ hv1⟩
  obtain ⟨τ, hτ, hG⟩ := N59_1Fin.ride hβ (f := id) continuousOn_id (injOn_id _)
    (fun τ hτ => subset_closure ⟨_, (N43_2Fin.path_of_fine (hf i)).maps (hlow hτ), rfl⟩) (subset_closure ⟨_, hz i, rfl⟩)
    hEs hEh le_rfl zero_lt_one le_rfl hr'.1 hrt ht'.2 (by rw [N7_4Fin.map_ident, N7_4Fin.map_ident, N60_4Fin.part_all]; exact heq) (φ := id)
    (by rw [N7_4Fin.map_ident]; exact ⟨continuous_id, monotone_id, rfl, rfl, fun _ _ => rfl⟩) hχ₀ hχ₀ fun τ hτ => N61_4Fin.ray_moves (hf i) (hlow hτ.le)
  exact ⟨i, τ, hlow hτ, germ_comp ⟨hu2, hv1⟩ ((cψ.cont.comp (cφ.cont.comp (by fun_prop))).continuousOn) hχ (fun x hx => congrArg value (hval x hx)) hG⟩

section Stitch

variable {G y : ℝ → ℂ} {B : Set ℝ} {s u T : ℝ} {σ τ : ℝ → ℝ}

/-- **The limit of matched arcs** (`N65_4Fin.fol_lim`, where the first path is continuous only), if the second path stays away from the points of the first one after the time `M`. -/
theorem lim_one {x y : ℝ → ℂ} {B : Set ℝ} {s U : ℝ} {σ : ℝ → ℝ} (hB : ∀ b ∈ B, ∀ a ≤ b, a ∈ B) (ay : ∀ b ∈ B, ContinuousAt y b)
    (ax : ContinuousOn x (Icc s U)) {M : ℝ} (hM : M ∈ B)
    (stay : ∀ t ∈ B, M < t → y t ∉ x '' Icc s U) (hsU : s < U) (h : ∀ q ∈ Ico s U, Fol x y s q σ ∧ σ q ∈ B) :
    ∃ T ∈ B, Fol x y s U (Function.update σ U T) := by
  have hmono : StrictMonoOn σ (Ico s U) := fun p hp q hq hpq => (h q hq).1.mono ⟨hp.1, hpq.le⟩ ⟨hq.1, le_rfl⟩ hpq
  have hpos : ∀ q ∈ Ico s U, y (σ q) = x q := fun q hq => (h q hq).1.pos q ⟨hq.1, le_rfl⟩
  have hle : ∀ q ∈ Ico s U, σ q ≤ M := fun q hq => not_lt.1 fun hlt => stay _ (h q hq).2 hlt ⟨q, ⟨hq.1, hq.2.le⟩, (hpos q hq).symm⟩
  have hbd : BddAbove (σ '' Ico s U) := ⟨M, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq⟩
  have hnev : (σ '' Ico s U).Nonempty := ⟨_, s, ⟨le_rfl, hsU⟩, rfl⟩
  set T := sSup (σ '' Ico s U) with hTd
  have hTB : T ∈ B := hB M hM T (csSup_le hnev (by rintro _ ⟨q, hq, rfl⟩; exact hle q hq))
  have hIo : Ico s U ∈ 𝓝[<] U := Ico_mem_nhdsLT hsU
  have hT : Tendsto σ (𝓝[<] U) (𝓝 T) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨_, ⟨q, hq, rfl⟩, haq⟩ := exists_lt_of_lt_csSup hnev ha
      filter_upwards [Ico_mem_nhdsLT hq.2] with r hr
      exact haq.trans_le (hmono.monotoneOn hq ⟨hq.1.trans hr.1, hr.2⟩ hr.1)
    · filter_upwards [hIo] with r hr
      exact (le_csSup hbd ⟨r, hr, rfl⟩).trans_lt ha
  have hlt : ∀ q ∈ Ico s U, σ q < T := fun q hq => by
    obtain ⟨r, hqr, hrU⟩ := exists_between hq.2
    exact (hmono hq ⟨hq.1.trans hqr.le, hrU⟩ hqr).trans_le (le_csSup hbd ⟨r, ⟨hq.1.trans hqr.le, hrU⟩, rfl⟩)
  have hyT : y T = x U := by
    have h1 : Tendsto (fun q => y (σ q)) (𝓝[<] U) (𝓝 (y T)) := (ay T hTB).tendsto.comp hT
    have h2 : Tendsto x (𝓝[<] U) (𝓝 (x U)) :=
      (ax U ⟨hsU.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT hsU) Ico_subset_Icc_self))
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hIo] with q hq using (hpos q hq).symm
  have hne : ∀ q ∈ Ico s U, Function.update σ U T q = σ q := fun q hq => Function.update_of_ne hq.2.ne _ _
  refine ⟨T, hTB, ?_, ?_, ?_⟩
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · have h1 : ContinuousWithinAt σ (Icc s U) q := by
        obtain ⟨r, hqr, hrU⟩ := exists_between hlt'
        refine ((h r ⟨hq.1.trans hqr.le, hrU⟩).1.cont q ⟨hq.1, hqr.le⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)] with p hp hpr using ⟨hp.1, hpr.le⟩
      refine h1.congr_of_eventuallyEq ?_ (Function.update_of_ne hlt'.ne _ _)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt')] with p hp
      exact Function.update_of_ne (ne_of_lt hp) _ _
    · have h1 : ContinuousWithinAt (Function.update σ q T) (Iio q) q := by
        rw [continuousWithinAt_update_same]
        exact hT.mono_left (nhdsWithin_mono _ sdiff_subset)
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun p hp => hp.2
  · intro p hp q hq hpq
    have hpU : p ∈ Ico s U := ⟨hp.1, hpq.trans_le hq.2⟩
    rw [hne p hpU]
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hmono hpU ⟨hq.1, hlt'⟩ hpq
    · rw [Function.update_self]; exact hlt p hpU
  · intro q hq
    rcases hq.2.lt_or_eq with hlt' | rfl
    · rw [hne q ⟨hq.1, hlt'⟩]; exact hpos q ⟨hq.1, hlt'⟩
    · rw [Function.update_self]; exact hyT

/-- **A path with the germs of the list is followed by one ray of the list.** -/
theorem stitch {ι : Type} {Y : ι → ℝ → ℂ} {A : ι → Set ℝ} (hdn : ∀ i, ∀ b ∈ A i, ∀ a ≤ b, a ∈ A i) (hop : ∀ i, IsOpen (A i))
    (hloc : ∀ i, ∀ b ∈ A i, LocArc (Y i) b) (keep : ∀ i j, ∀ a ∈ A i, ∀ b ∈ A j, Y i a = Y j b → Co (neg (Y i)) (neg (Y j)) (-a) (-b) → Co (Y i) (Y j) a b)
    (hsT : s < T) (hG : ContinuousOn G (Icc s T)) (stay : ∀ i, ∃ M ∈ A i, ∀ t ∈ A i, M < t → Y i t ∉ G '' Icc s T)
    (hger : ∀ a ∈ Ico s T, ∃ i, ∃ τ ∈ A i, Germ G (Y i) a τ) :
    ∃ i, ∃ σ : ℝ → ℝ, Fol G (Y i) s T σ ∧ σ T ∈ A i := by
  obtain ⟨i, τ₀, hτ₀, ε₀, hε₀, σ₀, e₀, f₀⟩ := hger s ⟨le_rfl, hsT⟩
  have hdn' := hdn i
  have hlc := hloc i
  have key : ∀ {v σ}, Fol G (Y i) s v σ → σ v ∈ A i → ∀ r ∈ Icc s v, σ r ∈ A i ∧ LocArc (Y i) (σ r) := fun hf hb r hr => by
    have := hdn' _ hb _ (hf.maps hr).2
    exact ⟨this, hlc _ this⟩
  obtain ⟨u, hu, huT, hub⟩ : ∃ u, s < u ∧ u < T ∧ Fol G (Y i) s u σ₀ ∧ σ₀ u ∈ A i := by
    have h1 : Fol G (Y i) s (s + ε₀) σ₀ := f₀.mono' (by linarith) le_rfl
    obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.1 (hop i) _ hτ₀
    obtain ⟨u, hu, a1, a2⟩ := h1.short (by linarith) (ε := min (d / 2) ((T - s) / 2)) (lt_min (by linarith) (by linarith))
    refine ⟨u, hu.1, by linarith [min_le_right (d / 2) ((T - s) / 2)], h1.mono' le_rfl hu.2, hb (Metric.mem_ball.2 ?_)⟩
    have h5 := (h1.mono' le_rfl hu.2).maps (r := u) ⟨hu.1.le, le_rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (d / 2) ((T - s) / 2), h5.1]
  refine ⟨i, ?_⟩
  set S : Set ℝ := {v | v ∈ Icc u T ∧ ∃ τ, EqOn τ σ₀ (Icc s u) ∧ Fol G (Y i) s v τ ∧ τ v ∈ A i} with hS
  have hs0 : s ∈ Icc s u := ⟨le_rfl, hu.le⟩
  have huS : u ∈ S := ⟨⟨le_rfl, huT.le⟩, σ₀, fun _ _ => rfl, hub.1, hub.2⟩
  have hbd : BddAbove S := ⟨T, fun v hv => hv.1.2⟩
  set V := sSup S with hV
  have huV : u ≤ V := le_csSup hbd huS
  have hVT : V ≤ T := csSup_le ⟨u, huS⟩ fun v hv => hv.1.2
  have hV1 : V ∈ S := by
    rcases huV.eq_or_lt with e | hlt
    · exact e ▸ huS
    have hdn1 : ∀ q ∈ Ico u V, q ∈ S := fun q hq => by
      obtain ⟨v, ⟨hv, τ, h1, h2, h3⟩, hqv⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ hq.2
      exact ⟨⟨hq.1, hq.2.le.trans hVT⟩, τ, h1, h2.mono' le_rfl hqv.le, (key h2 h3 q ⟨hu.le.trans hq.1, hqv.le⟩).1⟩
    choose! W hW using fun q (hq : q ∈ Ico u V) => (hdn1 q hq).2
    let ρ : ℝ → ℝ := fun r => if r ≤ u then σ₀ r else W r r
    have kk : ∀ q ∈ Ico u V, EqOn ρ (W q) (Icc s q) := fun q hq r hr => by
      show (if r ≤ u then σ₀ r else W r r) = _
      split_ifs with h1
      · exact ((hW q hq).1 ⟨hr.1, h1⟩).symm
      · have hr' : r ∈ Ico u V := ⟨(not_le.1 h1).le, hr.2.trans_lt hq.2⟩
        refine N65_4Fin.fol_unique (fun p hp => (key (hW r hr').2.1 (hW r hr').2.2 p hp).2) (hW r hr').2.1 ((hW q hq).2.1.mono' le_rfl hr.2) ?_ ⟨hr.1, le_rfl⟩
        rw [(hW r hr').1 hs0, (hW q hq).1 hs0]
    obtain ⟨M, hM, hst⟩ := stay i
    obtain ⟨T', hT', hf⟩ := lim_one (y := Y i) (σ := ρ) hdn' (fun b hb => (hlc b hb).contAt) (hG.mono (Icc_subset_Icc le_rfl hVT)) hM
      (fun t ht h h' => hst t ht h (image_mono (Icc_subset_Icc le_rfl hVT) h')) (hu.trans hlt) fun q hq => by
        have h1 : max q u ∈ Ico u V := ⟨le_max_right _ _, max_lt hq.2 hlt⟩
        refine ⟨N65_4Fin.fol_congr ((hW _ h1).2.1.mono' le_rfl (le_max_left _ _)) ((kk _ h1).mono (Icc_subset_Icc le_rfl (le_max_left _ _))), ?_⟩
        rw [kk _ h1 ⟨hq.1, le_max_left _ _⟩]
        exact (key (hW _ h1).2.1 (hW _ h1).2.2 q ⟨hq.1, le_max_left _ _⟩).1
    refine ⟨⟨huV, hVT⟩, _, fun r hr => ?_, hf, by rwa [Function.update_self]⟩
    rw [Function.update_of_ne (hr.2.trans_lt hlt).ne]
    exact ite_eq_left hr.2
  obtain ⟨-, τ, h1, h2, h3⟩ := hV1
  rcases hVT.eq_or_lt with e | hlt
  · exact ⟨τ, e ▸ h2, e ▸ h3⟩
  exfalso
  have hsV : s < V := hu.trans_le huV
  have hc : Co (neg G) (neg (Y i)) (-V) (-τ V) := ⟨-s, by linarith, fun r => -τ (-r), by simp, N28_4Fin.fol_neg h2⟩
  obtain ⟨j, τ', hτ', hgj⟩ := hger V ⟨hsV.le, hlt⟩
  have hc' : Co G (Y i) V (τ V) := by
    refine hgj.co.trans (keep j i _ hτ' _ h3 (hgj.pos.trans (h2.pos V ⟨hsV.le, le_rfl⟩).symm) ?_)
    exact hgj.co_neg.symm.trans hc
  obtain ⟨v, hv, ρ, hρ, hf⟩ := hc'
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hop i) _ h3
  obtain ⟨v', hv', a1, a2⟩ := hf.short hv (ε := min (ε / 2) (T - V)) (lt_min (by linarith) (by linarith))
  have hf' := hf.mono' le_rfl hv'.2
  have h4 : ρ v' ∈ A i := by
    refine hb (Metric.mem_ball.2 ?_)
    have h5 := (hf'.maps (r := v') ⟨hv'.1.le, le_rfl⟩).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (T - V)]
  refine absurd (le_csSup hbd (show v' ∈ S from ⟨⟨huV.trans hv'.1.le, by linarith [min_le_right (ε / 2) (T - V)]⟩,
    _, fun r hr => ?_, N28_4Fin.Fol.glue h2 hf' hsV.le hv'.1.le hρ.symm, ?_⟩)) (not_le.2 hv'.1)
  · show (if r ≤ V then τ r else ρ r) = σ₀ r
    rw [ite_eq_left (hr.2.trans huV)]; exact h1 hr
  · show (if v' ≤ V then τ v' else ρ v') ∈ A i
    rw [ite_eq_right (not_le.2 hv'.1)]; exact h4

end Stitch

end IGBlueprint.Lib.N65_3Fin
