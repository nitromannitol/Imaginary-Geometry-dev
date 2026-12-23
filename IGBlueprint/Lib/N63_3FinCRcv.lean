import IGBlueprint.Lib.N63_3FinCCon
import IGBlueprint.Lib.N63_3FinKap
import IGBlueprint.Lib.N63_3FinAWal
import IGBlueprint.Lib.N63_3FinCnd
import IGBlueprint.Lib.N63_3FinDefs
import IGBlueprint.Lib.N63_2FinWal

/-!
# Node 63.3: the receiver at a genuine point of the line, in a clean host

`M` is a chart of the half-plane whose field `G` is read from the field of the host. `host_rdg`: then `G` is read from the plane field through
`d.outC ∘ M`. `nwl_of`: near a real point which `M` maps to the half-line of the side `e`, the line is the ray of the first label of the side `e`, and it runs
towards the origin. `rcv`: the receiver. `cry_of`: a plane ray which arrives with the curve is carried by the receiver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N28_4Fin (Nice)
open IGBlueprint.Lib.N62_8Fin (real_mem_rim cap_rim mem_rim bv_mono)
open IGBlueprint.Lib.N63_1Fin (Ji Pw Pw_facts sh_sh)
open IGBlueprint.Lib.N36_2Fin (prj)

/-- **The field of a chart, read from the plane field of the host.** -/
theorem host_rdg {d : Host} (hk : 0 < dual d.K) (hc : d.clean) {M : SphereMap} {G : HField} {φ : ℝ}
    (h : Rdg (chi (dual d.K)) φ (Ji ∘ localCoord M) G (-d.g)) (hM : ∀ z ∈ H, M (pt z) = pt (localCoord M z) ∧ localCoord M z ∈ H) :
    Rdg (chi (dual d.K)) φ (localCoord (d.outC ∘ M)) G d.b.h := by
  have hv : d.C.valid := hc.2.1.1.1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, d.b.actual d.k d.i = shift d.b.h (m * period (dual d.K)) := ⟨(d.b.ray d.i .right).groundIndex, by rw [← N25_6Fin.flow_r hk]; rfl⟩
  have hg : -d.g = d.C.unsigned (dual d.K) d.z (d.b.actual d.k d.i) := neg_neg _
  have r1 : Rdg (chi (dual d.K)) (m * (2 * π)) (prj d.C d.z) (-d.g) d.b.h := by
    have r := lens_rdg hk hv (N63_2Fin.project_inj hc) d.z (d.b.actual d.k d.i)
    obtain ⟨A, hA, e⟩ := r.ex
    refine ⟨r.hol, r.inj, r.maps, A, hA, ?_⟩
    rw [hg, e, hm, sh_sh]
    congr 2; unfold period; ring
  have r2 := (h.comp r1).turn (-m)
  rw [show φ + m * (2 * π) + ((-m : ℤ) : ℝ) * (2 * π) = φ by push_cast; ring] at r2
  refine r2.congr fun z hz => ?_
  obtain ⟨e1, e2⟩ := hM z hz
  show value (d.C.chartAt d.z (exchange (M (pt z)))) = prj d.C d.z (Ji (localCoord M z))
  rw [e1, exc_pt e2, N34_5FinPrj.chartAt_pt hv _ (N63_1Fin.Ji_map e2)]; rfl

variable {d : Host} {k θ v : ℝ} {g : HField} {h : PlaneField} {F M : SphereMap} {y₀ δ : ℝ} {e : Side} {a : Passage} {ρ : ℝ → ℝ}

/-- **The receiver.** -/
theorem rcv (R : Rdg (chi k) θ (localCoord F) g h) (hF : ContinuousOn F (closure half)) (hi : InjOn F half) (hfin : MapsTo F half (onSphere ⊤))
    (hI : a.I = univ) (hl : ∀ t, LocArc a.pos t) (hN : Nwl F y₀ e a ρ δ) {J : Set ℝ} (hJ : J ∈ 𝓝 y₀) (hb : boundaryValue g J v) :
    ∃ D : Receiver, D.s = e ∧ D.F = F ∧ Rc0 (U := ⊤) k θ h g D v y₀ ∧ Wl D a ρ ∧ ∀ᶠ z in 𝓝 (y₀ : ℂ), 0 ≤ z.im → pt z ∈ D.rim := by
  obtain ⟨A, hA, hfld⟩ := R.ex
  obtain ⟨r₀, hr₀, HR⟩ := kap hF hi hfin hI hl hN A
  obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ y in 𝓝 y₀, y ∈ J from hJ)
  have hδ := hN.pos
  set r := min (min r₀ r₁) δ with hr
  have hr' : 0 < r := lt_min (lt_min hr₀ hr₁) hδ
  have hle0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hle1 : r ≤ r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hle2 : r ≤ δ := min_le_right _ _
  obtain ⟨c1, c2, c3, -⟩ := HR r hr' hle0
  have hcap : points (win (H ∩ ball (y₀ : ℂ) r)) ⊆ H := fun z hz => (interior_subset hz).1
  let D : Receiver := ⟨y₀, r, e, F, A⟩
  have hbs : D.base ⊆ Ioo (y₀ - δ) (y₀ + δ) := fun y hy => ⟨by have := hy.1; show y₀ - δ < y; exact lt_of_le_of_lt (by linarith) this,
    by have := hy.2; show y < y₀ + δ; exact lt_of_lt_of_le this (by linarith)⟩
  refine ⟨D, rfl, rfl, ⟨hr', bv_mono hb fun y hy => h2 y ?_, c1, c2, R.hol.mono hcap, ⟨hA.1.mono hcap, fun z hz => hA.2 z (hcap hz)⟩, c3, ?_,
    ⟨by show y₀ - r < y₀; linarith, by show y₀ < y₀ + r; linarith⟩⟩, ⟨hN.cont.mono hbs, hN.mono.mono hbs, fun y hy => ⟨hI ▸ mem_univ _, hN.wall y (hbs hy)⟩⟩, ?_⟩
  · rw [Real.ball_eq_Ioo]
    exact ⟨lt_of_le_of_lt (by linarith) (show y₀ - r < y from hy.1), lt_of_lt_of_le (show y < y₀ + r from hy.2) (by linarith)⟩
  · show restrictField D.cap g = _
    rw [hfld]
    exact N21_2.restrictField_pullAdd (U := ⊤) (V := hWin) hcap R.hol R.inj (fun _ _ => mem_univ _) (continuousOn_const.mul hA.1) _
  · filter_upwards [closedBall_mem_nhds (y₀ : ℂ) hr'] with z hz hz0
    exact mem_rim (d := D) hr' hz0 (by rwa [mem_closedBall, dist_eq_norm] at hz)

/-- The outward chart is injective on the closed half-plane. -/
theorem outC_inj (hc : d.clean) : InjOn d.outC (closure half) := fun p hp q hq h => by
  have h1 := hc.2.2.2.1 (N63_1Fin.exch_cl hp) (N63_1Fin.exch_cl hq) h
  rw [← N63_1Fin.exch_exch p, h1, N63_1Fin.exch_exch]

/-- **The line near a genuine point is a ray of the first label.** -/
theorem nwl_of (hc : d.clean) {E : PlaneRay} {T : ℝ → ℝ} (h1 : ContinuousOn T e.ray) (h2 : StrictAntiOn (fun y => e.sign * T y) e.ray)
    (hpos : a.pos = N28_4Fin.pos E d.z) (h3 : ∀ y ∈ e.ray, d.outC (realPt y) = pt (N28_4Fin.pos E d.z (T y)))
    (hM : MapsTo M half half) {p : ℝ → ℝ} (hδ : 0 < δ) (hp : ContinuousOn p (Ioo (y₀ - δ) (y₀ + δ))) (hm : StrictMonoOn p (Ioo (y₀ - δ) (y₀ + δ)))
    (hr : MapsTo p (Ioo (y₀ - δ) (y₀ + δ)) e.ray) (hMp : ∀ y ∈ Ioo (y₀ - δ) (y₀ + δ), M (realPt y) = realPt (p y)) :
    Nwl (d.outC ∘ M) y₀ e.opp a (T ∘ p) δ := by
  refine ⟨hδ, h1.comp hp hr, fun y hy y' hy' h => ?_, fun y hy => ?_, fun q hq y hy h => ?_⟩
  · have h4 := h2 (hr hy) (hr hy') (hm hy hy' h)
    have h5 := N63_1Fin.sign_opp e
    show e.opp.sign * T (p y) < e.opp.sign * T (p y')
    rw [h5]
    have h4 : e.sign * T (p y') < e.sign * T (p y) := h4
    linarith
  · show d.outC (M (realPt y)) = _
    rw [hMp y hy, h3 _ (hr hy), hpos]; rfl
  · have h4 : d.outC (M q) = d.outC (M (realPt y)) := h
    rw [hMp y hy] at h4
    have h5 := outC_inj hc (subset_closure (hM hq)) (N7_3Fin.realPt_mem _) h4
    exact N7_3Fin.realPt_not_half _ (h5 ▸ hM hq)

/-- **A ray which arrives with the curve is carried by the receiver.** -/
theorem cry_of {D : Receiver} {G : HField} {Z Y : Passage} {t₀ t b w κ : ℝ} {c : ℝ → Sph} (hF : D.F = d.outC ∘ M)
    (hr : ∀ᶠ z in 𝓝 (y₀ : ℂ), 0 ≤ z.im → pt z ∈ D.rim) (hG : Cmr k G Z t₀ t y₀ κ) (hc : ∀ r ∈ Icc t₀ t, M (pt (Z.pos r)) = c (r + b)) (hY : Y.I = univ)
    (hI : Inc (d.outC ∘ c) (Ps Y) (t + b) w) : ∃ t₁ ∈ Ico t₀ t, ∃ σ : ℝ → ℝ, σ t = w ∧ Cry D Z Y t₁ t σ := by
  obtain ⟨T₀, h0, v₀, φ, A⟩ := hI
  have hlt := hG.lt
  have htI : t ∈ Icc t₀ t := ⟨hlt.le, le_rfl⟩
  have h1 : ∀ᶠ r in 𝓝[Icc t₀ t] t, 0 ≤ (Z.pos r).im → pt (Z.pos r) ∈ D.rim := (hG.cont t htI).eventually (by rw [hG.at_]; exact hr)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set t₁ := max (max t₀ (T₀ - b)) (t - δ / 2) with ht₁
  have a1 : t₀ ≤ t₁ := (le_max_left _ _).trans (le_max_left _ _)
  have a2 : T₀ - b ≤ t₁ := (le_max_right _ _).trans (le_max_left _ _)
  have a3 : t - δ / 2 ≤ t₁ := le_max_right _ _
  have a4 : t₁ < t := max_lt (max_lt hlt (by linarith)) (by linarith)
  have hs : MapsTo (fun r => r + b) (Icc t₁ t) (Icc T₀ (t + b)) := fun r hr => ⟨by have := hr.1; show T₀ ≤ r + b; linarith, by have := hr.2; show r + b ≤ t + b; linarith⟩
  refine ⟨t₁, ⟨a1, a4⟩, fun r => φ (r + b), A.hi, A.cont.comp (by fun_prop) hs, fun r hr r' hr' h => A.mono (hs hr) (hs hr') (by linarith), fun r hr => ?_⟩
  have hr0 : r ∈ Icc t₀ t := ⟨a1.trans hr.1, hr.2⟩
  refine ⟨h2 ⟨?_, hr0⟩ (hG.up r hr0), hY ▸ mem_univ _, ?_⟩
  · rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]
  · rw [hF]
    show d.outC (M (pt (Z.pos r))) = _
    rw [hc r hr0]; exact A.eq _ (hs hr)

end IGBlueprint.Lib.N63_3Fin
