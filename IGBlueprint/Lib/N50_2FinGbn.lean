import IGBlueprint.Lib.N50_2FinGbm
import IGBlueprint.Lib.N50_2FinBst
import IGBlueprint.Lib.N50_2FinDet
import IGBlueprint.Lib.N50_2FinLas
import IGBlueprint.Lib.N50_2FinLkh

/-!
# Node 50.2, `LaterStep`: the band with its map, almost surely

`latAe`: for each clean host the band has a map `Φ` with one multiple of the period for the walls, the lower disk and all late lenses (`Lat`).
`lensAe`: the walls are proper lines with continuous arguments, and two lenses at the walls with a common point have the same chart and the same field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (wls)
open IGBlueprint.Lib.N36_2Fin (flw Fit Two dl swp law_swp measurable_swp)
open IGBlueprint.Lib.N29_1 (ProperLine)

/-- **The band with its map, almost surely.** -/
theorem latAe (A : Inp) : Every fun d => ∀ F C Z, Fra d F C → Chd d F C → BandEq d F C Z → ∃ Φ ζ j, Lat d F C Z Φ ζ j := by
  intro K z L R hK hR
  have hF := N48_3Fin.fill_dev hK.1 A.h362
  have hv := (A.h483 K hK).1
  have h2K := N48_1Fin.dual_wide hK
  have hu : ∀ i, ∀ᵐ h ∂N28_4Fin.plaw (N28_4Fin.sd (dual K)), ∀ l, Fit (dual K) (L i h) (R i h) l →
      (N36_2Fin.trv (dual K) (z i) l h).times (pt 0) = {0} := fun i => by
    filter_upwards [N48_1Fin.lensEq_of hK.1 hF.cont _ _ _ (hR.two i),
      N36_2Fin.ae_fit A.h343 A.h344 hK.1 (hR.two i) (N48_3Fin.bare_zero hK hF)] with h h1 h2 l hl
    rw [h1 l hl]; exact h2 l hl
  filter_upwards [mk_ae A K z L R hK hR, siteStep A K z L R hK hR, blo_ae A K z L R hK hR,
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (rv_ae A hK),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) (stg_ae hK.1),
    ae_all_iff.2 fun j => low_ae A hK (hR.two j) hv, ae_all_iff.2 hu, rad_ae A K z L R hK hR, rz_ae A K z L R hK hR,
    lns_ae A K z L R hK hR, one_ae A K z L R hK hR, tame_ae A K z L R hK hR]
    with h hM hS hB hV hG hf h0 hr hz hL hO hT i j hc F C Z hFra Kc hZ
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have S := hS i j hc
  obtain ⟨Q₀, θ₀, B⟩ := hB i j hc
  have Rr := hr i j hc
  obtain ⟨R₀, T₀, W⟩ := res_det hK M hc S B (hG j _ S.walls S.scaled) (hV j _ S.walls S.scaled) (hf j _ S.walls S.scaled).2.2.2 h2K
    (h0 i _ ⟨hc.2.1, hc.2.2.1⟩)
  obtain ⟨s₁, Cg⟩ := cfg_of M hc S B
  obtain ⟨ι, x, Rz'⟩ := hz i j hc
  obtain ⟨T, θ, Q, Ln, eθ, eQ⟩ := hL i j hc Q₀ θ₀ B
  obtain ⟨Z₁, G₁, O⟩ := hO i j hc F C hFra
  obtain ⟨Z₀, Φ, ζ, n, hZ₀, hL₀⟩ := bnp_lat hc S R₀ hFra Kc Rr Rz' B Cg W Ln eθ eQ O
  have e : Z₀ = Z := band_uniq hc S (hT i j hc) (fun _ _ => rfl) rfl hZ (eq_of hFra Rr hZ₀) (fun _ => rfl) fun _ h => h
  exact ⟨Φ, ζ, n, e ▸ hL₀⟩

/-- A wall: a proper line on the whole real line, with continuous arguments of its secants. -/
structure Wpa (a : Passage) : Prop where
  line : ProperLine a.pos
  I : a.I = univ
  sec : liftedSecants univ a.pos a.arg

theorem wpa_sheet {E : PlaneRay} (h : N28_4Fin.Nice E) (p : Seed) (θ : ℝ) (n j : ℤ) : Wpa (sheets p θ (E.addIndex n).sequence j) := by
  have h1 : ProperLine (sheets p θ (E.addIndex n).sequence j).pos := by rw [N34_5Fin.sheet_pos h]; exact N29_11Fin.properLine h _
  refine ⟨h1, N36_2Fin.sheet_I h p θ n j, ?_⟩
  have h2 : (sheets p θ (E.addIndex n).sequence j).arg = logSecants univ (sheets p θ (E.addIndex n).sequence j).pos := by
    have h3 : (sheets p θ (E.addIndex n).sequence j).arg = logSecants (sheets p θ (E.addIndex n).sequence j).I (sheets p θ (E.addIndex n).sequence j).pos := rfl
    rw [h3, N36_2Fin.sheet_I h]
  rw [h2]
  exact (N29_1.logSecants_spec h1).1

theorem inc_left (k : ℝ) (D : Walls) :
    incidentPair k D .left = (sheets (Seed.flow k 0 0) (π / 2) D.1 0, sheets (Seed.flow k 0 0) (-π / 2) D.2 1) := rfl

theorem wpa_wl {A B : PlaneRay} (hA : N28_4Fin.Nice A) (hB : N28_4Fin.Nice B) (n : ℤ) (k : ℝ) (s : Side) :
    Wpa (wl (incidentPair k (A.sequence, (B.addIndex n).sequence) .left).1 (incidentPair k (A.sequence, (B.addIndex n).sequence) .left).2 s) := by
  rw [inc_left]
  cases s
  · rw [wl_left]
    exact wpa_sheet hB _ _ _ _
  · rw [wl_right, show A.sequence = (A.addIndex 0).sequence by rw [N26_1Fin.addIndex_zero]]
    exact wpa_sheet hA _ _ _ _

/-- The facts on the lenses of one label. -/
structure Lsf (d : Host) : Prop where
  wpa : ∀ s, Wpa (wal d s)
  uni : ∀ l l' : Lens, Lwa d l → Lwa d l' → ∀ p ∈ points (l.window d.u), p ∈ points (l'.window d.u) →
    EqOn (l.chartAt d.u) (l'.chartAt d.u) (closure half) ∧ low d l = low d l'

theorem lens_uni (I : Inp) {K : ℝ} (hK : narrow K) {z : ℂ} {L R : PlaneField → Ray} (T : Two (dual K) z L R) :
    ∀ᵐ h ∂plaw (sd (dual K)), (∀ s, Wpa (wl (incidentPair (dual K) (wls (L h) (R h)) .left).1 (incidentPair (dual K) (wls (L h) (R h)) .left).2 s)) ∧
      ∀ l l' : Lens, l.atWalls (dual K) (wls (L h) (R h)) .left → l.scaled →
      l'.atWalls (dual K) (wls (L h) (R h)) .left → l'.scaled → ∀ p ∈ points (l.window z), p ∈ points (l'.window z) →
        EqOn (l.chartAt z) (l'.chartAt z) (closure half) := by
  have hk := flw hK.1
  have h2 := N48_1Fin.geoAt_ae I.h344 hk (N48_1Fin.dual_wide hK) T
  rw [← law_swp hk] at h2
  filter_upwards [N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont T, ae_of_ae_map (measurable_swp hk).aemeasurable h2]
    with h P g
  refine ⟨?_, fun l l' a1 a2 b1 b2 p hp hp' => ?_⟩
  · obtain ⟨A, B, n, nA, nB, w1, -, -⟩ := P.turn.walls
    rw [w1]
    exact wpa_wl nA nB n _
  · obtain ⟨N, -, -, -, -, H⟩ := P.lens hK
    obtain ⟨f1, e1, -⟩ := H l a1 a2
    obtain ⟨f2, e2, -⟩ := H l' b1 b2
    obtain ⟨A, B, n, nA, nB, -, w2, -⟩ := P.turn.walls
    obtain ⟨-, -, c2, -, -⟩ := N48_1Fin.fit_code g ⟨B, A, _, nB, nA, w2⟩ (P.disks' .right) (u := p) f1 f2
      (by rw [N48_1Fin.window_dl]; exact hp) (by rw [N48_1Fin.window_dl]; exact hp')
    intro x hx
    rw [← N36_2Fin.chartAt_dl l (-N - 1) z, ← N36_2Fin.chartAt_dl l' (-N - 1) z]
    exact congrArg (fun y => translate z (expPacked y)) (c2 hx)

/-- **The lenses of a clean host.** -/
theorem lensAe (A : Inp) : Every Lsf := by
  intro K z L R hK hR
  filter_upwards [ae_all_iff.2 fun j => lens_uni A hK (hR.two j), ae_all_iff.2 fun j => low_uni A hK (hR.two j)] with h h1 h2 i j _
  exact ⟨(h1 j).1, fun l l' a b p hp hp' => ⟨(h1 j).2 l l' a.1 a.2 b.1 b.2 p hp hp', (h2 j l l' a.1 a.2 b.1 b.2 p hp hp').2⟩⟩

end IGBlueprint.Lib.N50_2Fin
