import IGBlueprint.Lib.N29_13FinNoLapIn
import IGBlueprint.Lib.N29_13FinLapInj
import IGBlueprint.Lib.N29_13FinNoSelfDefs
import IGBlueprint.Lib.N29_13FinLoop

/-!
# Node 29.13: a path does not run along itself with additional turns

`noLapStep`: almost surely no flow path of the plane conic field runs along itself for ever after `i ≠ 0` turns around the
origin.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin
open IGBlueprint.Lib.N37_1Fin (angUp)
open IGBlueprint.Lib.N31_6Fin (turn)
open IGBlueprint.Lib.N28_2FinPer (outer)

theorem no_lap {p : Seed} (hp : p.good) {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
    {φ : ℝ} {w : ℂ} {H : PlaneField} {z : ℝ → ℂ}
    (h1 : ∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) → ∃ f δ, Fam hk hG φ H s f δ ∧ Lap p φ s δ)
    (h2 : ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F φ w g ∧ Fits p.q p H L g) (hz : Continuous z)
    (hfl : ∀ t, Fl hk hG F φ w p H z t) (hloc : ∀ t, ∃ d > 0, InjOn z (ball t d))
    (hloop : ∀ a b, a < b → z a = z b → InjOn z (Ico a b) → ¬ ∃ᶠ s in 𝓝[<] a, z s ∈ outer (z '' Icc a b))
    {i : ℤ} {s₀ : ℝ} {R : ℝ → ℝ} (hi : i ≠ 0) (hc : ContinuousOn R (Ici s₀)) (hmono : StrictMonoOn R (Ici s₀))
    (hlt : ∀ t ∈ Ici s₀, t < R t) (hR : ∀ t ∈ Ici s₀, z (R t) = deck i (z t)) : False := by
  obtain ⟨a, ha, hinj⟩ := lap_simple hz hloc hloop hc hlt hi hR
  have hI : Ici a ⊆ Ici s₀ := Ici_subset_Ici.2 ha
  replace hc := hc.mono hI
  replace hmono := hmono.mono hI
  replace hlt : ∀ t ∈ Ici a, t < R t := fun t ht => hlt t (hI ht)
  replace hR : ∀ t ∈ Ici a, z (R t) = deck i (z t) := fun t ht => hR t (hI ht)
  obtain ⟨ℓ, hℓ, heℓ, hℓR⟩ := lap_secant hz hinj hc hmono hlt hi hR
  set t := a + 1 with ht
  have hat : a < t := by linarith
  have htR : t < R t := hlt t hat.le
  set b := R t with hb
  have hab : a < b := hat.trans htR
  have hDom : Dom a b ⊆ {q : ℝ × ℝ | a ≤ q.1 ∧ q.1 < q.2} := fun q hq => ⟨hq.1, hq.2.1⟩
  obtain ⟨s, hs, hcov⟩ := exists_labels hz hfl a b
  obtain ⟨f, δ, hF, hL⟩ := h1 s hs
  obtain ⟨N, hN⟩ := exists_phase hF hs hab hz (hℓ.mono hDom) (fun q hq => heℓ q (hDom hq)) fun t ht => by
    obtain ⟨L, hL, ho⟩ := hcov t ht
    obtain ⟨g, hg, hfit⟩ := h2 L (hs L hL)
    exact ⟨L, hL, ho, exists_fw hF hL (hs L hL) hg hfit (hfl t) ho⟩
  obtain ⟨L, hL1, ho, n, v, hv, hPa⟩ := hN t ⟨hat.le, htR.le⟩
  obtain ⟨L', hL1', ho', n', v', hv', hPb⟩ := hN (R t) ⟨hab.le, le_rfl⟩
  have hzz : Complex.exp (z (R t)) = Complex.exp (z t) := by rw [hR t hat.le, N29_1.exp_deck]
  have e1 : (cp p.q φ L n (δ L n)).pos v = Complex.exp (z t) := hv.germ.pos
  have e2 : (cp p.q φ L' n' (δ L' n')).pos v' = Complex.exp (z (R t)) := hv'.germ.pos
  have hfr : (cp p.q φ L n (δ L n)).freshAt (cp p.q (angUp p φ (-i)) L' n' (δ L' n')) v v' :=
    ⟨hv.fresh, hv'.fresh, e1.trans (hzz.symm.trans e2.symm)⟩
  obtain ⟨O, T, hr⟩ := hL i L hL1 L' hL1' n n' hv.seed hv'.seed v v' hfr (by rw [e1]; exact ho.1)
    (by rw [e1, ← hzz]; exact ho'.1) (by
      rw [e1, ho.2, ← hzz, ho'.2, hR t hat.le]; rfl)
  -- the strands which come in have a common arc
  have hfol : Fol (ex z) (ex z) a t R := by
    refine ⟨hc.mono fun x hx => hx.1, hmono.mono fun x hx => hx.1, fun r hr => ?_⟩
    show Complex.exp (z (R r)) = Complex.exp (z r)
    rw [hR r hr.1, N29_1.exp_deck]
  have hco : Co (neg (ex z)) (neg (ex z)) (-t) (-(R t)) :=
    ⟨-a, by show -t < -a; linarith, fun r => -R (-r), by simp, fol_neg hfol⟩
  have h3 : Co (neg (cp p.q φ L n (δ L n)).pos) (neg (cp p.q φ L' n' (δ L' n')).pos) (-v) (-v') :=
    ((Germ.symm hv.germ).co_neg.trans hco).trans hv'.germ.co_neg
  have hin : (cp p.q φ L n (δ L n)).sameIn (cp p.q φ L' n' (δ L' n')) v v' :=
    (sameIn_iff (fw_isPath hF hL1 hv) (fw_isPath hF hL1' hv') hv.fresh.2.1.1 hv'.fresh.2.1.1).2 h3
  have hm := (hr.1 hin).1
  have hPb' : Ph z ℓ a b (cp p.q (angUp p φ (-i)) L' n' (δ L' n')) (R t) v' N := hPb
  exact hi (lap_offset hp hk (no_lap_in hPa hPb' hat le_rfl hc hmono hlt hR hℓR hm))

/-- A flow path is locally injective in the log plane. -/
theorem Run.loc {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
    {φ : ℝ} {w : ℂ} {H : PlaneField} {u₀ : ℂ} {z : ℝ → ℂ} (h : Run hk hG F φ w H u₀ z) (t : ℝ) :
    ∃ d > 0, InjOn z (ball t d) := by
  obtain ⟨d, hd, -, h⟩ := (h.fl t).locArc
  refine ⟨d, hd, fun x hx y hy he => h ?_ ?_ (congrArg Complex.exp he)⟩
  · rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall hx
  · rw [← Real.closedBall_eq_Icc]; exact ball_subset_closedBall hy

/-- **The step `NoLapStep`.** -/
theorem noLapStep {p : Seed} (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) {F : WPField (sd p.q).r → PlaneRay}
    {Φ : WPField p.r → PlaneRay} {S : ℝ → PlaneField → Ray} (φ : ℝ) (w : ℂ) (hp : p.good)
    (hF : PlaneVersion (sd p.q) F) (hS : ∀ α, Smp p Φ α (S α)) : NoLapStep p hk hG F φ w := by
  have h1 : ∀ᵐ H ∂plaw p, ∀ j : ℤ, (∀ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) →
      ∃ f δ, Fam hk hG (φ + j * p.r / p.σ) H s f δ ∧ Lap p (φ + j * p.r / p.σ) s δ) ∧
      ∀ L : Lab, L.ok ⊤ → ∃ g, Gd hk hG F (φ + j * p.r / p.σ) w g ∧ Fits p.q p H L g :=
    ae_all_iff.2 fun j => (ae_lap frozen27_5 hp hk hG hS _).and
      (ae_lift hk hp (fits_conic hp) (ae_gd frozen27_3 frozen27_5 N28_2Proof.n28_2 hk hG hF _ w))
  filter_upwards [h1, loopStep hk hG φ w hp hF hS] with H h1 h2 j u₀ z hz i s R hi hc hm hlt hR
  exact no_lap hp (h1 j).1 (h1 j).2 hz.cont hz.fl hz.loc (h2 j u₀ z hz) hi hc hm hlt hR

end IGBlueprint.Lib.N29_13Fin
