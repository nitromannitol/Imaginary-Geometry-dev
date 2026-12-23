import IGBlueprint.Lib.N50_2FinStp
import IGBlueprint.Lib.N48_1FinDisk
import IGBlueprint.Lib.N48_2FinRev
import IGBlueprint.Lib.N36_2FinLaw

/-!
# Node 50.2: the two disks of a clean host

`exists_pair`: a list of marks with two given labels and their rays. `Pr d`: what holds for almost every field for each clean host: the contour with
the rays from a list which contains the two labels. `low_ae`: an almost sure property of the critical pair holds for the field of each disk of the
past. `siteStep`: the step `SiteStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Two flw dl swp law_swp measurable_swp Fit fld)
open IGBlueprint.Lib.N48_1Fin (diskAt_spec)

variable {K : ℝ} {d : Host} {h : PlaneField}

/-- **A list of marks with two given labels.** -/
theorem exists_pair {k : ℝ} (hk : flowing k) {z w : ℂ} (hzw : z ≠ w) {L R L₁ R₁ : PlaneField → Ray} (h : Two k z L R) (h₁ : Two k w L₁ R₁) :
    ∃ (q : ℕ → ℂ) (L' R' : ℕ → PlaneField → Ray) (a b : ℕ), Sites q w ∧ (∀ i, Two k (q i) (L' i) (R' i)) ∧ q a = z ∧ q b = w ∧
      L' a = L ∧ R' a = R ∧ L' b = L₁ ∧ R' b = R₁ := by
  obtain ⟨q, hq, hr⟩ := N34_5Fin.exists_sites (fun _ => z) w
  obtain ⟨a, ha⟩ := hr 0
  obtain ⟨b, hb⟩ := hq.mem
  have ha : q a = z := ha
  have hab : a ≠ b := fun e => hzw (by rw [← ha, ← hb, e])
  choose A B hAB using fun j => N36_2Fin.exists_two hk (q j)
  refine ⟨q, fun j => if j = a then L else if j = b then L₁ else A j, fun j => if j = a then R else if j = b then R₁ else B j, a, b, hq,
    fun j => ?_, ha, hb, ite_eq_left rfl, ite_eq_left rfl, ?_, ?_⟩
  · by_cases h1 : j = a
    · subst h1; simp only [ite_true, ha]; exact h
    · by_cases h2 : j = b
      · subst h2; simp only [h1, ite_false, ite_true, hb]; exact h₁
      · simp only [h1, h2, ite_false]; exact hAB j
  · simp [hab.symm]
  · simp [hab.symm]

/-- **The marks of a host.** -/
structure Mk (d : Host) (q : ℕ → ℂ) (L R : ℕ → Ray) (a b : ℕ) : Prop where
  sites : Sites q d.u
  geo : Geo d.k q L R d.c
  z : q a = d.z
  u : q b = d.u
  wz : wls (L a) (R a) = d.b.walls d.i
  wu : wls (L b) (R b) = d.b.walls d.j

/-- **The marks exist**, almost surely. -/
theorem mk_ae (I : Inp) : Every fun d => ∃ q L R a b, Mk d q L R a b := by
  intro K z L R hK hR
  have hk := flw hK.1
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hzw : z i = z j
  · refine ae_of_all _ fun h hc => absurd hc.1 ?_
    show ¬ (ctr (dual K) h).through (z i) < (ctr (dual K) h).through (z j)
    rw [hzw]; exact lt_irrefl _
  · obtain ⟨q, L', R', a, b, hq, hT, ha, hb, e1, e2, e3, e4⟩ := exists_pair hk hzw (hR.two i) (hR.two j)
    filter_upwards [N36_2Fin.geo_ae I.h343 I.h344 hk hq hT] with h G _
    refine ⟨q, fun i => L' i h, fun i => R' i h, a, b, hq, G, ha, hb, ?_, ?_⟩
    · show wls (L' a h) (R' a h) = _
      rw [e1, e2]; rfl
    · show wls (L' b h) (R' b h) = _
      rw [e3, e4]; rfl

/-- **The field of each disk of the past.** -/
theorem low_ae (I : Inp) (hK : narrow K) {z : ℂ} {L R : PlaneField → Ray} (T : Two (dual K) z L R) {Ψ : HField → Prop}
    (hΨ : ∀ᵐ g ∂(criticalPair K).field K, Ψ g) : ∀ᵐ h ∂plaw (sd (dual K)), ∀ l : Lens, l.atWalls (dual K) (wls (L h) (R h)) .left → l.scaled →
      Ψ (l.lowerField (dual K) z (wallSection (dual K) L id h)) := by
  have hk := flw hK.1
  have h1 : ∀ᵐ g ∂Word.bare.field K, Ψ (reverseSigned K g) := by
    rw [← N48_1Fin.law_rev (by linarith [hK.1])] at hΨ
    exact ae_of_ae_map (N48_1Fin.meas_revSigned K).aemeasurable hΨ
  have h2 := N36_2Fin.ae_fit I.h343 I.h344 hK.1 T h1
  rw [← law_swp hk] at h2
  filter_upwards [N48_1Fin.past_ae I.h344 hK (N48_3Fin.fill_dev hK.1 I.h362).cont T, ae_of_ae_map (measurable_swp hk).aemeasurable h2]
    with h P h3 l hl hs
  obtain ⟨N, -, -, -, -, H⟩ := P.lens hK
  obtain ⟨hF, e, -⟩ := H l hl hs
  rw [e]
  have h4 := h3 _ hF
  have e2 : ∀ g : HField, reverseSigned K (-g) = signedIn (dual K) g := fun g => by rw [N48_1Fin.rev_exch, N48_1Fin.in_exch, neg_neg]
  unfold fld at h4
  rw [e2] at h4
  exact h4

/-- **The curve of the critical pair**, almost surely. -/
theorem rv_ae (I : Inp) (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, ∃ A₀, N48_2Fin.Rv A₀ (pairedFill K g) := by
  have hF := N48_3Fin.fill_dev hK.1 I.h362
  filter_upwards [N48_3Fin.pair_ae hK hF, N48_3Fin.to_pair hK hF.shape, (I.h483 K hK).1] with g h1 h2 h3
  exact ⟨_, N48_3Fin.pair_run h2, h1.1, h3.2.1, h1.2.2.1, h1.2.2.2⟩

namespace Mk
variable {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ}

/-- The second label is in the future of the first one. -/
theorem mem_right (M : Mk d q L R a b) (hc : d.clean) : d.u ∈ points (d.c.openSide d.z .right) := by
  have h1 := M.geo.prj_act (N36_2Fin.site M.sites b) a
  rw [M.z, M.u] at h1
  exact h1.1 hc.1

/-- The first label is in the past of the second one. -/
theorem mem_left (M : Mk d q L R a b) (hc : d.clean) : d.z ∈ points (d.c.openSide d.u .left) := by
  have h1 := N48_2Fin.left_eq M.geo M.sites b
  rw [M.u] at h1
  rw [h1]
  rintro ⟨r, hr, e⟩
  obtain ⟨_, _, _, F, _, _⟩ := M.geo.world
  have h2 := F.once _ (mem_range_self a) r (by rw [e, M.z])
  rw [M.z] at h2
  rw [h2] at hr
  exact absurd hc.1 (not_lt.2 hr)

end Mk

theorem chart_mem {l : Lens} (hv : l.valid) {z u : ℂ} (hu : u ∈ points (l.window z)) :
    InverseOn (l.chartAt z) half (pt u) ∈ half ∧ l.chartAt z (InverseOn (l.chartAt z) half (pt u)) = pt u := by
  have h1 := N34_5FinPrj.img_window hv z
  have h2 : pt u ∈ l.chartAt z '' half := h1 ▸ mem_image_of_mem _ hu
  exact Classical.epsilon_spec (p := fun x => x ∈ half ∧ l.chartAt z x = pt u) h2

theorem exch_half {x : Sph} (hx : x ∈ half) : exchange x ∈ half := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [N6_3.exchange_pt (N43_5Fin.ne_zero_of_H hw)]
  exact ⟨_, N43_5Fin.ivt_mem hw, rfl⟩

/-- **Step `SiteStep`.** -/
theorem siteStep : SiteStep := by
  intro I K z L R hK hR
  have h2K := N48_1Fin.dual_wide hK
  filter_upwards [mk_ae I K z L R hK hR, ae_all_iff.2 fun j => low_ae I hK (hR.two j) (rv_ae I hK)] with h hM hV i j hc
  set d := hst K z L R h i j with hd
  obtain ⟨q, L', R', a, b, M⟩ := hM i j hc
  have DC : d.c.onDisks d.k (d.b.walls d.i) d.z .right := by
    have := M.geo.many h2K a .right
    rw [M.wz, M.z] at this; exact this
  have DV : d.c.onDisks d.k (d.b.walls d.j) d.u .left := by
    have := M.geo.many h2K b .left
    rw [M.wu, M.u] at this; exact this
  obtain ⟨c1, c2, c3⟩ := diskAt_spec DC (M.mem_right hc)
  obtain ⟨v1, v2, v3⟩ := diskAt_spec DV (M.mem_left hc)
  have phy : ∀ {l : Lens} {x y : ℂ}, y ∈ points (l.window x) → y - x ∈ l.physical := fun {l x y} hy => by
    rw [N34_5FinPrj.points_window] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rwa [add_sub_cancel_right]
  obtain ⟨⟨y, hy, ey⟩, e1⟩ := chart_mem c1.1.1 c3
  have hq : d.q = y := by show value _ = y; exact (congrArg value ey).symm
  -- the label in the coordinates of the lower disk
  obtain ⟨g1, g2⟩ := chart_mem v1.1.1 v3
  have hqV : d.qV ∈ H := by
    have h1 : ∃ x, x ∈ half ∧ d.inV x = pt d.z := ⟨_, exch_half g1, by
      show d.V.chartAt d.u (exchange (exchange _)) = _
      rw [N3_2.exchange_exchange]; exact g2⟩
    obtain ⟨⟨w, hw, e⟩, -⟩ := Classical.epsilon_spec h1
    show value (InverseOn d.inV half (pt d.z)) ∈ H
    rw [show InverseOn d.inV half (pt d.z) = pt w from e.symm]; exact hw
  have hinj : InjOn d.V.project H := by
    have h1 := DV.1.injOn
    obtain ⟨-, li⟩ := N34_5FinDsk.lift_conf v1.1.1
    have sub : points d.V.dom ⊆ (incidentPair d.k (d.b.walls d.j) .left).1.gapRegion (incidentPair d.k (d.b.walls d.j) .left).2 := by
      obtain ⟨x, -, e⟩ := v1.1.2.1
      show points (diskAt d.k (d.b.walls d.j) .left (d.z - d.u)).dom ⊆ _
      rw [e]; exact connectedComponentIn_subset _ _
    have hm : ∀ x ∈ H, d.V.liftMap x ∈ points d.V.dom := fun x hx => N29_8Lens.dom_image v1.1.1 ▸ mem_image_of_mem _ hx
    intro x hx y hy e
    refine li hx hy (h1 (sub (hm x hx)) (sub (hm y hy)) ?_)
    exact congrArg (· + d.u) (show Complex.exp (d.V.liftMap x) = Complex.exp (d.V.liftMap y) from e)
  obtain ⟨A₀, hA⟩ := hV j d.V v1 v2
  exact ⟨by rw [hq]; exact hy, by rw [hq]; show d.inC (pt y) = _; rw [ey]; exact e1, phy v3, phy c3, v1, v2, (DV.2.2 _ v1).1, (DC.2.2 _ c1).1, hinj, hA.cut hqV⟩

end IGBlueprint.Lib.N50_2Fin
