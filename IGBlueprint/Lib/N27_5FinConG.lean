import IGBlueprint.Lib.N27_5FinConF
import IGBlueprint.Lib.N27_5Cap

/-!
# Node 27.5, the conic side: a stretch of a ray in a tip chart

`ChordQ`: the statement of `chord_hits` for one sample of the chord. `arc_in_cap`: an arc of a stopped ray which starts
at the tip and stays in the disc off the past lies in the image of one cap. `hits_of_matched`: such a stretch is
represented as soon as the ray and its field are read from a chord with `ChordQ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_5Fin

open IGBlueprint IGBlueprint.Lib.N27_3Fin
open IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N22_1Fin (Adm)
open IGBlueprint.Lib.N43_1Fin (Basis)
open IGBlueprint.Lib.N27_1Fin (phiL aC Logs phys kcap)
open IGBlueprint.Lib.N30_2Fin (cell cell_subset)
open IGBlueprint.Lib.N28_2Fin (arc)

/-- The statement of `chord_hits` for one sample. -/
def ChordQ {ι : Type} (k : ℝ) (q : ℕ → ℂ) (w : ι → Window × Window) (F : ℂ → ℂ) (A : ℂ → ℝ) (a : ℝ)
    (y : Curve × HField) : Prop :=
  (y.1.Simple ∧ y.1.start = pt 0 ∧ y.1.trace ⊆ closure half ∧ y.1.finish = pole) ∧
  ∀ (U : Window) (h : Fld U), (∀ u ∈ points (mid a 1), F u ∈ points U) →
    (∀ O : Window, points O ⊆ points (mid a 1) → restrictField O y.2 = pullAdd O F (fun v => -chi k * A v) h) →
    ∀ t t', 0 < t → t < t' → t' ≤ 1 → (∀ s ∈ Ioc 0 t', y.1.run s ∈ pt '' kcap a (1 / 4)) →
    ∀ O' D : Set ℂ, IsOpen O' → IsOpen D → F (value (y.1.run t)) ∈ O' →
      (∀ s ∈ Icc t t', F (value (y.1.run s)) ∈ D) →
      HitsK (.flow k 0 0) 0 q w h O' D ((y.1.part t t').map (atInfinity F))

/-- **An arc from the tip in the disc and off the past lies in the image of one cap.** -/
theorem arc_in_cap {Φ : ℂ → ℂ} {c q₀ : ℂ} {ρ : ℝ} {K : Set ℂ} (hd : DifferentiableOn ℂ Φ H)
    (hB : BijOn Φ H (cell c ρ q₀ K)) {η : ℝ → ℂ} (hη : Continuous η) {s v : ℝ} (hsv : s < v)
    (hst : ∀ y ∈ Ioc s v, η y ∈ ball c ρ ∧ η y ∉ K)
    (hε : ∀ ε > 0, ∃ d > 0, ball (η s) d \ K ⊆ Φ '' (H ∩ ball 0 ε)) :
    ∃ n : ℕ, ∀ y ∈ Ioc s v, ∃ u ∈ kcap (n + 1) (1 / 4), η y = Φ u := by
  set g := Function.invFunOn Φ H with hg
  have hgl : ∀ u ∈ H, g (Φ u) = u := hB.injOn.leftInvOn_invFunOn
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  -- near the tip
  have near : ∀ ε > 0, ∀ᶠ y in 𝓝[>] s, ∃ u ∈ H ∩ ball 0 ε, Φ u = η y := fun ε h => by
    obtain ⟨d, hd0, h1⟩ := hε ε h
    have h2 : ∀ᶠ y in 𝓝[>] s, η y ∈ ball (η s) d :=
      (hη.tendsto s).mono_left nhdsWithin_le_nhds (ball_mem_nhds _ hd0)
    filter_upwards [h2, Ioc_mem_nhdsGT hsv] with y a1 a2
    exact h1 ⟨a1, (hst y a2).2⟩
  -- the whole arc is in the component
  have hcell : ∀ y ∈ Ioc s v, η y ∈ cell c ρ q₀ K := by
    obtain ⟨y₀, ⟨u, hu, hu'⟩, hy₀⟩ := ((near 1 one_pos).and (Ioc_mem_nhdsGT hsv)).exists
    have h1 : η y₀ ∈ cell c ρ q₀ K := hu' ▸ hB.mapsTo hu.1
    have h2 : IsPreconnected (η '' Ioc s v) := isPreconnected_Ioc.image _ hη.continuousOn
    have h3 := h2.subset_connectedComponentIn ⟨y₀, hy₀, rfl⟩
      (F := ball c ρ \ K) (by rintro _ ⟨y, hy, rfl⟩; exact hst y hy)
    intro y hy
    have h4 := h3 ⟨y, hy, rfl⟩
    unfold cell at h1 ⊢
    rwa [connectedComponentIn_eq h1]
  have hgc : ContinuousOn g (cell c ρ q₀ K) := by
    refine continuousOn_iff.2 fun y hy t ht hyt => ?_
    obtain ⟨u, hu, rfl⟩ := hB.surjOn hy
    rw [hgl u hu] at hyt
    refine ⟨Φ '' (t ∩ H), SmallGammaGeodesics.CC.isOpen_image_conf (ht.inter hH) (hd.mono inter_subset_right)
      (hB.injOn.mono inter_subset_right), ⟨u, ⟨hyt, hu⟩, rfl⟩, ?_⟩
    rintro _ ⟨⟨u', hu', rfl⟩, -⟩
    show g (Φ u') ∈ t
    rw [hgl u' hu'.2]; exact hu'.1
  have hgm : ∀ y ∈ cell c ρ q₀ K, g y ∈ H ∧ Φ (g y) = y := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hB.surjOn hy
    rw [hgl u hu]; exact ⟨hu, rfl⟩
  obtain ⟨n, hn⟩ := exists_cap (u := fun y => g (η y)) hsv (hgc.comp hη.continuousOn hcell)
    (fun y hy => (hgm _ (hcell y hy)).1) (Metric.tendsto_nhds.2 fun ε hε' => by
      filter_upwards [near ε hε'] with y ⟨u, hu, hu'⟩
      rw [← hu', hgl u hu.1]; exact hu.2) (show (0 : ℝ) < 1 / 4 by norm_num)
  exact ⟨n, fun y hy => ⟨_, hn y hy, (hgm _ (hcell y hy)).2.symm⟩⟩

variable {e : PlaneRay} {s : ℝ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ} {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} {l : Sheet} {U V : Window}
  {m : ℤ} {p : Seed} {ι : Type} {q : ℕ → ℂ} {w : ι → Window × Window} {c : ℂ} {ρ : ℝ}

/-- **A stretch of a ray which is read from a chord is represented.** -/
theorem hits_of_matched (hp : p.good) (X : ∀ n : ℕ, TipX e s p V o G k₀ δ ℓ₁ ℓ₂ ℓ₃ (n + 1) 1) {q₀ : ℂ}
    (hB : BijOn (chartMap e s o G) H (cell (c - l.z) ρ q₀ (e.trace s)))
    (hε : ∀ ε > 0, ∃ d > 0, ball (e.η s) d \ e.trace s ⊆ chartMap e s o G '' (H ∩ ball 0 ε))
    (hl : l.over (ballWin c ρ)) (hcU : ∀ y ∈ ball c ρ, y - l.z ∈ points U)
    (hlog : ∀ u ∈ H, phiL (e.trace s) ℓ₁ u = l.log (chartMap e s o G u + l.z) + (-m : ℤ) * (2 * π * Complex.I))
    {x : ExitPair U} (hx : x.1.absolute s = e.absolute s) (hA : Adm p V x.1)
    (hQ : ∀ n : ℕ, ∃ y, ChordQ p.q q w (fun u => chartMap e s o G u + l.z)
      (fun v => aC (e.trace s) ℓ₁ ℓ₂ ℓ₃ v + m * fullTurn) (n + 1) y ∧
      Matched e s p o G k₀ δ ℓ₁ ℓ₂ ℓ₃ (n + 1) 1 x y)
    {r v : ℝ} (hsr : s < r) (hrv : r < v) (hv : v ≤ x.1.exitTime V)
    (hst : ∀ y ∈ Ioc s v, x.1.η y ∈ ball (c - l.z) ρ ∧ x.1.η y ∉ x.1.trace s) {O' D : Set ℂ} (hO' : IsOpen O')
    (hD : IsOpen D) (hr : x.1.η r + l.z ∈ O') (hrD : ∀ y ∈ Icc r v, x.1.η y + l.z ∈ D) :
    HitsK (.flow p.q 0 0) 0 q w (sheetF p l m (ballWin c ρ) x.2) O' D (arc (fun y => x.1.η y + l.z) r v) := by
  have hsv := hsr.trans hrv
  have hpast : ∀ u ≤ s, x.1.η u = e.η u := fun u hu => by
    have h1 := congrArg (fun a => PlaneRay.η a u) hx
    have h2 : x.1.η (min s u) = e.η (min s u) := h1
    rwa [min_eq_right hu] at h2
  have htr : x.1.trace s = e.trace s := by
    show insert 0 (x.1.η '' Iic s) = insert 0 (e.η '' Iic s)
    exact congrArg (insert 0) (image_congr (s := Iic s) fun u hu => hpast u hu)
  have X0 := X 0
  obtain ⟨n, hn⟩ := arc_in_cap X0.C.phys_diff hB hA.continuous_η hsv
    (fun y hy => ⟨(hst y hy).1, htr ▸ (hst y hy).2⟩) (by rw [hpast s le_rfl]; exact hε)
  obtain ⟨y, ⟨⟨y1, y2, y3, y4⟩, hy⟩, hM⟩ := hQ n
  have hin : ∀ y ∈ Ioc s v, ∃ u ∈ kcap ((n : ℝ) + 1) (1 / 4), x.1.η y = phys (e.trace s) o (G u) := hn
  -- the ray is simple there
  obtain ⟨σ, -, hσm, hσ0, hσ1, hσ⟩ := N27_5Cap.cap_follow (X n) hx hA (hsv.trans_le hv) hM y1 y2 y3 y4 hsv hin
  have hσI : ∀ y ∈ Ioc s v, σ y ∈ unitInterval := fun u hu =>
    ⟨hσ0 ▸ (hσm ⟨le_rfl, hsv.le⟩ (Ioc_subset_Icc_self hu) hu.1).le,
      (hσm.monotoneOn (Ioc_subset_Icc_self hu) ⟨hsv.le, le_rfl⟩ hu.2).trans hσ1.le⟩
  have hinj : InjOn x.1.η (Ioc s v) := fun u hu u' hu' h => by
    obtain ⟨a1, a2, a3⟩ := hσ u hu
    obtain ⟨b1, b2, b3⟩ := hσ u' hu'
    have h1 := X0.C.phys_inj a2.1 b2.1 (a3.symm.trans (h.trans b3))
    have h2 : y.1.run (σ u) = y.1.run (σ u') := by rw [a1, b1, h1]
    exact hσm.injOn (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hu') (y1 (hσI u hu) (hσI u' hu') h2)
  have hIr : Icc r v ⊆ Ioc s v := fun u hu => ⟨hsr.trans_le hu.1, hu.2⟩
  obtain ⟨t, t', ht, htt, ht1, h1, h2, h3, h4⟩ := N27_5Cap.send_core hp l.z (X n) hx hA (hsv.trans_le hv) hM y1 y2 y3
    y4 hsr hrv hv hin (hinj.mono hIr) fun u hu u' hu' h => by
      rcases le_or_gt u s with h5 | h5
      · exact (hst u' (hIr hu')).2 (h ▸ mem_insert_of_mem _ ⟨u, h5, rfl⟩)
      · exact absurd (hinj ⟨h5, hu.le.trans hrv.le⟩ (hIr hu') h) (hu.trans_le hu'.1).ne
  have hpb : points (ballWin c ρ) = ball c ρ := isOpen_ball.interior_eq
  have hmap : ∀ u ∈ H, chartMap e s o G u + l.z ∈ points (ballWin c ρ) := fun u hu => by
    have h5 := (cell_subset _ _ _ _ (hB.mapsTo hu)).1
    rw [hpb, mem_ball_iff_norm]
    rw [mem_ball_iff_norm] at h5
    rwa [show chartMap e s o G u + l.z - c = chartMap e s o G u - (c - l.z) by ring]
  have h5 := hy (ballWin c ρ) (sheetF p l m (ballWin c ρ) x.2) (fun u hu => hmap u (mid_up hu)) (fun O hO => by
      have := field_match X0.C X0.L hl hlog hmap le_rfl (fun w hw => hcU w (hpb ▸ hw)) hM.2 hO
      rwa [N28_2Fin.restrict_self] at this) t t' ht htt ht1 h1 O' D hO' hD (by rw [h2] at hr; exact hr)
    fun u hu => by
      obtain ⟨y', hy', h6⟩ := h3 u hu
      have := hrD y' hy'
      rw [h6] at this; exact this
  rw [← h4]; exact h5

end IGBlueprint.Lib.N27_5Fin
