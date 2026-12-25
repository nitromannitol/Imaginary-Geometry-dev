import IGBlueprint.Lib.PrintedP5Exterior
import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.N30_1PastGeometry
import IGBlueprint.Lib.PrintedP5S6aDefs
import IGBlueprint.Lib.N23_1Capacity
import IGBlueprint.Lib.N22_1ChgGeo

/-!
# Fresh times of a ray generated up to a finite time

The times of a stretch `(s, r)` at which the ray is off its earlier trace are dense. If the ray is simple on the
stretch, then round each such time there is an arc of the ray which shows both its sides near the point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib

variable {e : PlaneRay}

/-- The tip at a later time of a ray generated up to `Tm` is in the closure of the earlier domain. -/
theorem tip_old_to {a : PlaneRay} {Tm : ℝ} (hg : a.geometricTo Tm) {s r : ℝ} (hsr : s ≤ r) (hr : r ≤ Tm) :
    pt (a.η r) ∈ closure (a.domain s) := by
  have ht : a.atTip r := (hg.2.2.2 r hr).2.1
  have htip := ArcNonconstancy.mapsTo_closure ht.1.1
    (ArcNonconstancy.unitCircle_subset (SectorSeparation.cpt_mem_unitCircle (a.w r)))
  rw [ht.2] at htip
  exact closure_mono (N21_3.unboundedComp_anti (N21_3.trace_mono a hsr)) htip

/-- The canonical property passes to earlier times. -/
theorem canonicalTo_to {a : PlaneRay} {S T : ℝ} (h : a.canonicalTo T) (hST : S ≤ T) : a.canonicalTo S :=
  ⟨IGBlueprint.Lib.N30_1PastGeometry.geometricTo_mono h.1 hST,
    fun s t hst ht => h.2.1 s t hst (ht.trans hST), fun s t hst ht => h.2.2 s t hst (ht.trans hST)⟩

/-- `exterior_near` for a ray generated up to a finite time. -/
theorem exterior_near_to {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) {v T : ℝ} (hv : v < T) (hTm : T ≤ Tm) {B : Set ℂ}
    (hB : IsOpen B) (h0 : (0 : ℂ) ∉ B) (hin : ∀ m ∈ Icc v T, e.η m ∈ B)
    (once : ∀ m ≤ T, ∀ m' ≤ T, e.η m ∈ B → e.η m' = e.η m → m' = m) :
    ∀ᶠ z in 𝓝 (e.η v), z ∉ e.trace T → pt z ∈ e.domain T := by
  have hc : ContinuousOn e.η (Iic Tm) := hg.2.2.1
  obtain ⟨s, hsv, hs⟩ : ∃ s < v, ∀ m ∈ Icc s T, e.η m ∈ B := by
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.1
      ((hc.continuousAt (Iic_mem_nhds (show v < Tm from hv.trans_le hTm))).preimage_mem_nhds (hB.mem_nhds (hin v ⟨le_rfl, hv.le⟩)))
    refine ⟨v - δ / 2, by linarith, fun m hm => ?_⟩
    rcases le_or_gt v m with h | h
    · exact hin m ⟨h, hm.2⟩
    · refine hd ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hm.1]
  have hsT : s < T := hsv.trans hv
  have HK : N24_3Fin.Hull (e.trace s) := N24_3Fin.hull_trace hg (hsT.le.trans hTm)
  have HT : N24_3Fin.Hull (e.trace T) := N24_3Fin.hull_trace hg hTm
  have offK : N24_3Fin.ext (e.trace s) ⊆ (e.trace s)ᶜ := fun x hx h =>
    connectedComponentIn_subset _ _ hx ⟨x, h, rfl⟩
  have offT : N24_3Fin.ext (e.trace T) ⊆ (e.trace T)ᶜ := fun x hx h =>
    connectedComponentIn_subset _ _ hx ⟨x, h, rfl⟩
  have hopen : IsOpen (unboundedComp (e.trace s)) := HK.isClosed_pt.isOpen_compl.connectedComponentIn
  -- the trace is the earlier trace and a simple arc, with one common point
  set A := e.η '' Icc s T with hA
  have hi : InjOn e.η (Icc s T) := fun x hx y hy hxy => once y hy.2 x hx.2 (hs y hy) hxy
  have hun : e.trace T = e.trace s ∪ A := by
    unfold PlaneRay.trace
    rw [insert_union, hA, ← image_union, Iic_union_Icc_eq_Iic hsT.le]
  have hcap : e.trace s ∩ A = {e.η s} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_insert_of_mem _ ⟨s, mem_Iic.2 le_rfl, rfl⟩, ⟨s, ⟨le_rfl, hsT.le⟩, rfl⟩⟩)
    rintro x ⟨hx, m, hm, rfl⟩
    rcases hx with hx | ⟨m', hm', hx⟩
    · exact absurd (hx ▸ hs m hm) h0
    · have h1 : m' = m := once m hm.2 m' (le_trans hm' hsT.le) (hs m hm) hx
      have h2 : m = s := le_antisymm (h1 ▸ hm') hm.1
      rw [h2]
      rfl
  -- the point is in the earlier domain
  have hvB : e.η v ∈ B := hs v ⟨hsv.le, hv.le⟩
  have hvK : e.η v ∉ e.trace s := by
    rintro (h | ⟨m, hm, h⟩)
    · exact h0 (h ▸ hvB)
    · have h1 : m = v := once v hv.le m (le_trans hm hsT.le) hvB h
      exact absurd (h1 ▸ hm : v ≤ s) (not_le.2 hsv)
  have hvD : pt (e.η v) ∈ unboundedComp (e.trace s) := by
    by_contra h
    obtain ⟨y, hy, hye⟩ := N29_6.frontier_unboundedComp_subset HK.comp
      (show pt (e.η v) ∈ frontier (unboundedComp (e.trace s)) from
        ⟨tip_old_to hg hsv.le (hv.le.trans hTm), by rwa [hopen.interior_eq]⟩)
    exact hvK (OnePoint.coe_injective hye ▸ hy)
  filter_upwards [(hopen.preimage OnePoint.continuous_coe).mem_nhds hvD] with z hz hzT
  -- a point far away which is in both domains
  obtain ⟨y, hyK, hyT⟩ := (HK.ext_cocompact.and HT.ext_cocompact).exists
  have hyT' : y ∉ e.trace s ∪ A := hun ▸ offT hyT
  have hzT' : z ∉ e.trace s ∪ A := hun ▸ hzT
  have c1 : y ∈ connectedComponentIn (e.trace s)ᶜ z := HK.isPreconnected_ext.subset_connectedComponentIn hz offK hyK
  have c2 : y ∈ connectedComponentIn Aᶜ z :=
    joined_off_arc hsT (hc.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hTm))) hi (fun h => hzT' (Or.inr h)) fun h => hyT' (Or.inr h)
  have key := QuantumZipper.CA.Topo.janiszewski HK.comp (isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.2 hTm))))
    (hcap ▸ isPreconnected_singleton) hzT' hyT' c1 c2
  rw [← hA, ← hun] at key
  have hpre : IsPreconnected (pt '' connectedComponentIn (e.trace T)ᶜ z) :=
    isPreconnected_connectedComponentIn.image pt OnePoint.continuous_coe.continuousOn
  have hsub : pt '' connectedComponentIn (e.trace T)ᶜ z ⊆ (pt '' e.trace T)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact connectedComponentIn_subset _ _ hx (OnePoint.coe_injective he ▸ hx')
  have hyD : pt y ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole := hyT
  show pt z ∈ connectedComponentIn (pt '' e.trace T)ᶜ pole
  rw [connectedComponentIn_eq hyD]
  exact hpre.subset_connectedComponentIn ⟨y, key, rfl⟩ hsub ⟨z, mem_connectedComponentIn hzT, rfl⟩

/-- The fresh times are dense. -/
theorem fresh_dense {Tm : ℝ} (hg : e.geometricTo Tm) {s a b : ℝ} (hsa : s ≤ a) (hab : a < b) (hbT : b ≤ Tm) :
    ∃ t ∈ Ioo a b, e.η t ∉ e.trace s := by
  have h := N29_1.not_retrace_of_atTip (e := e) (a := (2 * a + b) / 3) (b := (a + 2 * b) / 3) (by linarith)
    (hg.2.2.2 _ (by linarith : (2 * a + b) / 3 ≤ Tm)).2.1 (hg.2.2.2 _ (by linarith : (a + 2 * b) / 3 ≤ Tm)).2.1
  obtain ⟨_, ⟨t, ht, rfl⟩, hn⟩ := not_subset.1 h
  refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun hm => hn ?_⟩
  exact insert_subset_insert (image_mono (Iic_subset_Iic.2 (by linarith : s ≤ (2 * a + b) / 3))) hm

theorem fresh_closure {Tm : ℝ} (hg : e.geometricTo Tm) (s r : ℝ) (hrT : r ≤ Tm) :
    Ioo s r ⊆ closure {t | t ∈ Ioo s r ∧ e.η t ∉ e.trace s} := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, ht, hn⟩ := fresh_dense hg (s := s) (a := x) (b := min r (x + ε)) hx.1.le
    (lt_min hx.2 (by linarith)) ((min_le_left _ _).trans hrT)
  refine ⟨t, ⟨⟨hx.1.trans ht.1, ht.2.trans_le (min_le_left _ _)⟩, hn⟩, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 ht.1)]
  linarith [ht.2.trans_le (min_le_right r (x + ε))]

/-- Round a fresh time of a simple stretch the ray is fresh and simple. -/
theorem fresh_window {Tm : ℝ} (hg : e.geometricTo Tm) {s r t₀ : ℝ} (hrT : r ≤ Tm) (ht₀ : t₀ ∈ Ioo s r) (hf : e.η t₀ ∉ e.trace s)
    (hinj : InjOn e.η (Icc s r)) :
    ∃ u t₁ : ℝ, s < u ∧ u < t₀ ∧ t₀ < t₁ ∧ t₁ < r ∧ InjOn e.η (Icc u t₁) ∧
      Disjoint (e.η '' Ioc u t₁) (e.trace u) := by
  have hcl : IsClosed (e.trace s) := N22_1Chg.geo_closed hg (show s ≤ Tm by linarith [ht₀.1, ht₀.2])
  have hO : IsOpen (e.η ⁻¹' (e.trace s)ᶜ ∩ Ioo s r) :=
    by
      rw [inter_comm]
      exact (hg.2.2.1.mono fun t ht => mem_Iic.2 (ht.2.le.trans hrT)).isOpen_inter_preimage isOpen_Ioo
        hcl.isOpen_compl
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hO t₀ ⟨hf, ht₀⟩
  have hm : ∀ t ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2), e.η t ∉ e.trace s ∧ t ∈ Ioo s r := fun t ht => by
    refine hb ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hu := hm (t₀ - δ / 2) ⟨le_rfl, by linarith⟩
  have h1 := hm (t₀ + δ / 2) ⟨by linarith, le_rfl⟩
  refine ⟨t₀ - δ / 2, t₀ + δ / 2, hu.2.1, by linarith, by linarith, h1.2.2,
    hinj.mono (Icc_subset_Icc hu.2.1.le h1.2.2.le), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ hmem
  have htt := hm t ⟨ht.1.le, ht.2⟩
  rcases mem_insert_iff.1 hmem with h0 | ⟨y, hy, hyt⟩
  · exact htt.1 (mem_insert_iff.2 (Or.inl h0))
  rcases le_or_gt y s with hys | hys
  · exact htt.1 (mem_insert_of_mem _ ⟨y, hys, hyt⟩)
  have he : y = t := hinj ⟨hys.le, le_trans hy hu.2.2.le⟩ ⟨htt.2.1.le, htt.2.2.le⟩ hyt
  have hy' : y ≤ t₀ - δ / 2 := hy
  linarith [ht.1]

/-- The piece of `e` from `u` to `t₁`, moved by `q`, on `[0, 1]`. -/
def freshArc (e : PlaneRay) (q : ℂ) (u t₁ τ : ℝ) : ℂ := e.η (u + (t₁ - u) * τ) + q

/-- **A fresh tip arc is an arc of the ray**, at the time `t₁` and on every small disk round the point at `t₀`. -/
theorem fresh_arcRay {Tm : ℝ} (hg : e.geometricTo Tm) {u t₀ t₁ : ℝ} (hut : u < t₀) (ht : t₀ < t₁) (hTm : t₁ ≤ Tm) (hp : e.canonicalTo t₁)
    (hinj : InjOn e.η (Icc u t₁)) (hfr : Disjoint (e.η '' Ioc u t₁) (e.trace u)) (q : ℂ) :
    ContinuousOn (freshArc e q u t₁) (Icc 0 1) ∧ InjOn (freshArc e q u t₁) (Icc 0 1) ∧
      (t₀ - u) / (t₁ - u) ∈ Ioo (0 : ℝ) 1 ∧ freshArc e q u t₁ ((t₀ - u) / (t₁ - u)) = e.η t₀ + q ∧
      ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, freshArc e q u t₁ 0 ∉ closedBall (e.η t₀ + q) ρ ∧
        freshArc e q u t₁ 1 ∉ closedBall (e.η t₀ + q) ρ ∧
        ArcRay e t₁ q (freshArc e q u t₁) (e.η t₀ + q) ρ := by
  have hd : 0 < t₁ - u := by linarith
  have hc : ContinuousOn e.η (Iic Tm) := hg.2.2.1
  have hm : MapsTo (fun τ : ℝ => u + (t₁ - u) * τ) (Icc 0 1) (Icc u t₁) := fun τ hτ =>
    ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have h0 : freshArc e q u t₁ 0 = e.η u + q := by
    unfold freshArc
    rw [mul_zero, add_zero]
  have h1 : freshArc e q u t₁ 1 = e.η t₁ + q := by
    unfold freshArc
    rw [mul_one, add_sub_cancel]
  have himg : freshArc e q u t₁ '' Icc 0 1 = (fun s => e.η s + q) '' Icc u t₁ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      exact ⟨_, hm hτ, rfl⟩
    · rintro _ ⟨m, hm', rfl⟩
      refine ⟨(m - u) / (t₁ - u), ⟨div_nonneg (by linarith [hm'.1]) hd.le,
        (div_le_one hd).2 (by linarith [hm'.2])⟩, ?_⟩
      show e.η (u + (t₁ - u) * ((m - u) / (t₁ - u))) + q = e.η m + q
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨?_, ?_, ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩, ?_, ?_⟩
  · exact (hc.comp (by fun_prop : Continuous fun τ : ℝ => u + (t₁ - u) * τ).continuousOn
      fun τ hτ => mem_Iic.2 ((hm hτ).2.trans hTm)).add continuousOn_const
  · intro a ha b hb hab
    have h := hinj (hm ha) (hm hb) (add_right_cancel hab)
    exact mul_left_cancel₀ hd.ne' (add_left_cancel h)
  · unfold freshArc
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hcl : IsClosed (e.trace u) := N22_1Chg.geo_closed hg (show u ≤ Tm by linarith)
  have ht0 : e.η t₀ ∉ e.trace u := Set.disjoint_left.1 hfr ⟨t₀, ⟨hut, ht.le⟩, rfl⟩
  obtain ⟨r₁, hr₁, hb1⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ ht0
  have hext : ∀ᶠ z in 𝓝 (e.η t₀), z ∉ e.trace t₁ → pt z ∈ e.domain t₁ := by
    refine exterior_near_to hg ht hTm (B := (e.trace u)ᶜ) hcl.isOpen_compl (fun h => h (mem_insert _ _))
      (fun m hm' => Set.disjoint_left.1 hfr ⟨m, ⟨hut.trans_le hm'.1, hm'.2⟩, rfl⟩) ?_
    intro m hm₁ m' hm₂ hB heq
    have a1 : u < m := by
      by_contra h
      exact hB (mem_insert_of_mem _ ⟨m, not_lt.1 h, rfl⟩)
    have a2 : u < m' := by
      by_contra h
      exact hB (mem_insert_of_mem _ ⟨m', not_lt.1 h, heq⟩)
    exact hinj ⟨a2.le, hm₂⟩ ⟨a1.le, hm₁⟩ heq
  obtain ⟨r₂, hr₂, hb2⟩ := Metric.eventually_nhds_iff_ball.1 hext
  have hu0 : 0 < dist (e.η u) (e.η t₀) := dist_pos.2 fun h =>
    hut.ne (hinj ⟨le_rfl, (hut.trans ht).le⟩ ⟨hut.le, ht.le⟩ h)
  have h10 : 0 < dist (e.η t₁) (e.η t₀) := dist_pos.2 fun h =>
    ht.ne' (hinj ⟨(hut.trans ht).le, le_rfl⟩ ⟨hut.le, ht.le⟩ h)
  refine ⟨min (min r₁ r₂) (min (dist (e.η u) (e.η t₀)) (dist (e.η t₁) (e.η t₀))) / 2,
    half_pos (lt_min (lt_min hr₁ hr₂) (lt_min hu0 h10)), fun ρ hρ => ?_⟩
  have hpos : 0 < min (min r₁ r₂) (min (dist (e.η u) (e.η t₀)) (dist (e.η t₁) (e.η t₀))) :=
    lt_min (lt_min hr₁ hr₂) (lt_min hu0 h10)
  have hlt : ρ < min (min r₁ r₂) (min (dist (e.η u) (e.η t₀)) (dist (e.η t₁) (e.η t₀))) :=
    lt_of_le_of_lt hρ.2 (half_lt_self hpos)
  have k1 : ρ < r₁ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : ρ < r₂ := hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : ρ < dist (e.η u) (e.η t₀) := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : ρ < dist (e.η t₁) (e.η t₀) := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsh : ∀ z : ℂ, dist (z - q) (e.η t₀) = dist z (e.η t₀ + q) := fun z => by
    rw [← dist_add_right (z - q) (e.η t₀) q, sub_add_cancel]
  have hcond : ∀ z ∈ closedBall (e.η t₀ + q) ρ, z - q ∈ e.trace t₁ → z ∈ freshArc e q u t₁ '' Icc 0 1 := by
    intro z hz hzt
    rw [himg]
    have hzb : z - q ∈ ball (e.η t₀) r₁ := by
      rw [mem_ball, hsh]
      exact lt_of_le_of_lt (mem_closedBall.1 hz) k1
    rcases mem_insert_iff.1 hzt with hz0 | ⟨y, hy, hyz⟩
    · exact absurd (mem_insert_iff.2 (Or.inl hz0)) (hb1 hzb)
    rcases le_or_gt y u with hyu | hyu
    · exact absurd (show z - q ∈ e.trace u from mem_insert_of_mem (0 : ℂ)
        (show z - q ∈ e.η '' Iic u from ⟨y, hyu, hyz⟩)) (hb1 hzb)
    exact ⟨y, ⟨hyu.le, hy⟩, by
      show e.η y + q = z
      rw [hyz, sub_add_cancel]⟩
  refine ⟨?_, ?_, hp, ⟨u, t₁, hut.trans ht, le_rfl, hinj, h0.symm, h1.symm, himg.symm⟩, hcond, ?_⟩
  · rw [h0, mem_closedBall, dist_add_right]
    exact not_le.2 k3
  · rw [h1, mem_closedBall, dist_add_right]
    exact not_le.2 k4
  · intro z hz
    have hzb : z - q ∈ ball (e.η t₀) r₂ := by
      rw [mem_ball, hsh]
      exact lt_trans (mem_ball.1 hz.1) k2
    exact hb2 _ hzb fun h => hz.2 (hcond z (ball_subset_closedBall hz.1) h)

/-- A point of the ray off an earlier trace is exterior to it. -/
theorem fresh_mem_exterior {e : PlaneRay} {Tm : ℝ} (hg : e.geometricTo Tm) {u m : ℝ} (hum : u ≤ m) (hmT : m ≤ Tm)
    (hm : e.η m ∉ e.trace u) :
    e.η m ∈ e.exterior u := by
  have hcl : IsClosed (e.trace u) := N22_1Chg.geo_closed hg (hum.trans hmT)
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hm
  have htip := tip_old_to hg hum hmT
  have hBo : IsOpen (pt '' ball (e.η m) ρ) := OnePoint.isOpenMap_coe _ isOpen_ball
  obtain ⟨p, hpB, hpD⟩ := mem_closure_iff.1 htip _ hBo ⟨_, mem_ball_self hρ, rfl⟩
  have hpre : IsPreconnected (pt '' ball (e.η m) ρ) :=
    (convex_ball _ _).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hsub : pt '' ball (e.η m) ρ ⊆ (pt '' e.trace u)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact hb hx (OnePoint.coe_injective he ▸ hx')
  show pt (e.η m) ∈ connectedComponentIn (pt '' e.trace u)ᶜ pole
  rw [connectedComponentIn_eq hpD]
  exact hpre.subset_connectedComponentIn hpB hsub ⟨_, mem_ball_self hρ, rfl⟩

end IGBlueprint.PrintedP5
