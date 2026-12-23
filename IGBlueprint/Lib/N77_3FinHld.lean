import IGBlueprint.Lib.N77_3FinFac
import IGBlueprint.Lib.N77_3FinGls

/-!
# Node 77.3: the ribbon read in a larger disk

`Hold B f G φ`: the chart of the ribbon `B` is `f ∘ φ` for the chart `f` of the disk `G`. `Flk B` are the boundary points of the
chart of `B` on the free flanks. Near their images nothing of the half-plane is missing in the image of `φ` (`Good`); there `φ`
is real and has single values (`fibre`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N77_3Fin.Sup

open IGBlueprint
open IGBlueprint.Lib.N13_1Fin (Sem Fine)
open IGBlueprint.Lib.N7_3Fin (closed_cases realPt_not_half realPt_mem realPt_inj)
open IGBlueprint.Lib.N17_2Chart (mem_half pt_zero_mem pole_mem)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {φ f : SphereMap} {G : Region} {B : Ribbon}

/-- The boundary points of the chart of the ribbon on the free flanks. -/
def Flk (B : Ribbon) : Set Sph := {y | y ∈ closure half ∧ y ∉ half ∧ B.chart y ∈ B.endFlanks}

/-- A boundary point near which the image of `φ` is all of the half-plane. -/
def Good (φ : SphereMap) : Set Sph := {p | p ∈ closure half ∧ p ∉ half ∧ ∀ᶠ x in 𝓝[half] p, x ∈ φ '' half}

/-- **The ribbon read in the chart `f` of a larger disk `G`**, through the factor `φ`. -/
structure Hold (B : Ribbon) (f : SphereMap) (G : Region) (φ : SphereMap) : Prop where
  val : B.valid
  ext : Extended f half G
  sem : Sem φ
  fac : ∀ z ∈ closure half, f (φ z) = B.chart z
  sub : B.outer ⊆ G
  zero : φ (pt 0) = pt 0
  top : φ pole = pole
  near : ∀ y ∈ Flk B, ∀ᶠ x in 𝓝[half] (φ y), f x ∈ B.outer
  fl0 : pt 0 ∈ Flk B
  flp : pole ∈ Flk B

theorem pt0_not : pt 0 ∉ half := by
  have := realPt_not_half 0
  rwa [N7_3Fin.realPt_zero] at this

/-- Near the two ends every boundary point is on a flank. -/
theorem flk_near (hB : B.valid) {p : Sph} (h : ∀ᶠ u in 𝓝[half] p, B.chart u ∈ B.inner) :
    ∀ᶠ y in 𝓝 p, y ∈ closure half → y ∉ half → y ∈ Flk B := by
  obtain ⟨O, hO, hpO, h1⟩ := mem_nhdsWithin.1 h
  filter_upwards [hO.mem_nhds hpO] with y hy hyc hyn
  refine ⟨hyc, hyn, ?_⟩
  have hne : (𝓝[half] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
  have h2 : B.chart y ∈ closure B.inner := by
    refine mem_closure_of_tendsto ((hB.1.1.2 y hyc).mono_left (nhdsWithin_mono y subset_closure)) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hy)] with z hz hz'
    exact h1 ⟨hz', hz⟩
  by_contra h3
  exact ext_out hB.1.1 hyc hyn (hB.2.2.1 ⟨h2, h3⟩)

theorem flk_ends (hB : B.valid) (he : endsFull B) : pt 0 ∈ Flk B ∧ pole ∈ Flk B := by
  obtain ⟨h1, h2⟩ := eventually_sup.1 he.2.1
  exact ⟨(flk_near hB h1).self_of_nhds pt_zero_mem pt0_not,
    (flk_near hB h2).self_of_nhds pole_mem N17_2Comp.pole_not_mem_half⟩

/-- The ribbon read in its own chart. -/
theorem hold_self (hB : B.valid) (he : endsFull B) : Hold B B.chart B.outer id where
  val := hB
  ext := hB.1.1
  sem := ⟨continuousOn_id, injOn_id _, mapsTo_id _, differentiableOn_id⟩
  fac := fun _ _ => rfl
  sub := subset_rfl
  zero := rfl
  top := rfl
  near := fun y _ => by filter_upwards [self_mem_nhdsWithin] with x hx using hB.1.1.1.2.2.1.mapsTo hx
  fl0 := (flk_ends hB he).1
  flp := (flk_ends hB he).2

/-- **The ribbon in a larger disk**: the factor, and the places of the accesses. -/
theorem hold_of (hB : B.valid) (he : endsFull B) (hs : Ribbon.sitsIn B f G) :
    ∃ φ, Hold B f G φ ∧ ∀ u ∈ closure half, ∀ z, Ribbon.access B f u z ↔ φ u = z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  obtain ⟨φ, hφ, hf⟩ := factor h1.1 hB.1.1 h2
  have key : ∀ u ∈ closure half, ∀ z, Ribbon.access B f u z ↔ φ u = z := by
    intro u hu z
    have hne : (𝓝[half] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hu
    have e : InverseOn f half ∘ B.chart =ᶠ[𝓝[half] u] φ := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h2 : InverseOn f half (B.chart x) ∈ half ∧ f (InverseOn f half (B.chart x)) = B.chart x :=
        Classical.epsilon_spec (⟨φ x, hφ.up hx, hf x (subset_closure hx)⟩ : ∃ y, y ∈ half ∧ f y = B.chart x)
      exact h1.1.1.2.2.1.injOn h2.1 (hφ.up hx) (h2.2.trans (hf x (subset_closure hx)).symm)
    have h6 : Tendsto φ (𝓝[half] u) (𝓝 (φ u)) := (hφ.cont u hu).mono_left (nhdsWithin_mono u subset_closure)
    unfold Ribbon.access
    rw [tendsto_congr' e]
    exact ⟨fun h => tendsto_nhds_unique h6 h, fun h => h ▸ h6⟩
  exact ⟨φ, ⟨hB, h1.1, hφ, hf, h2, (key _ pt_zero_mem _).1 h3, (key _ pole_mem _).1 h4,
    fun y hy => h5 y ⟨hy.1, hy.2.1⟩ _ hy.2.2 ((key y hy.1 _).2 rfl), (flk_ends hB he).1, (flk_ends hB he).2⟩, key⟩

namespace Hold

theorem out (H : Hold B f G φ) {y : Sph} (hy : y ∈ closure half) (hn : y ∉ half) : φ y ∉ φ '' half := by
  rintro ⟨z, hz, e⟩
  refine ext_out H.val.1.1 hy hn ?_
  rw [← H.fac y hy, ← e, H.fac z (subset_closure hz)]
  exact H.val.1.1.1.2.2.1.mapsTo hz

/-- Points of the half-plane over the outer part of the ribbon are values of the factor. -/
theorem back (H : Hold B f G φ) {x : Sph} (hx : x ∈ half) (h : f x ∈ B.outer) : ∃ y ∈ half, φ y = x := by
  obtain ⟨y, hy, e⟩ := H.val.1.1.1.2.2.1.surjOn h
  exact ⟨y, hy, H.ext.1.2.2.1.injOn (H.sem.up hy) hx ((H.fac y (subset_closure hy)).trans e)⟩

theorem good (H : Hold B f G φ) {y : Sph} (hy : y ∈ Flk B) : φ y ∈ Good φ := by
  have h1 : ∀ᶠ x in 𝓝[half] (φ y), x ∈ φ '' half := by
    filter_upwards [self_mem_nhdsWithin, H.near y hy] with x hx hx'
    exact H.back hx hx'
  refine ⟨H.sem.maps hy.1, fun hh => ?_, h1⟩
  rw [N17_2Far.isOpen_half.nhdsWithin_eq hh] at h1
  exact H.out hy.1 hy.2.1 h1.self_of_nhds

end Hold

/-- The good points are open in the boundary. -/
theorem good_near {p : Sph} (hp : p ∈ Good φ) : ∀ᶠ p' in 𝓝 p, p' ∈ closure half → p' ∉ half → p' ∈ Good φ := by
  obtain ⟨O, hO, hpO, h1⟩ := mem_nhdsWithin.1 hp.2.2
  filter_upwards [hO.mem_nhds hpO] with y hy hyc hyn
  exact ⟨hyc, hyn, mem_nhdsWithin.2 ⟨O, hO, hy, h1⟩⟩

namespace Hold

theorem inner (H : Hold B f G φ) : Inner φ where
  sem := H.sem
  zero := H.zero
  inf := H.top
  near := by
    have h1 := (H.good H.fl0).2.2
    rw [H.zero] at h1
    obtain ⟨O, hO, hpO, h2⟩ := mem_nhdsWithin.1 h1
    obtain ⟨δ, hδ, h3⟩ := Metric.isOpen_iff.1 (hO.preimage OnePoint.continuous_coe) 0 hpO
    refine ⟨δ / 2, by positivity, ?_⟩
    rintro p ⟨hp, hd⟩
    obtain ⟨z, hz, rfl⟩ := hp
    exact h2 ⟨h3 (mem_ball_zero_iff.2 ((pt_disk.1 hd).trans_lt (by linarith))), mem_half.2 hz⟩
  far := by
    have h1 := (H.good H.flp).2.2
    rw [H.top] at h1
    obtain ⟨O, hO, hpO, h2⟩ := mem_nhdsWithin.1 h1
    obtain ⟨ρ, -, h3⟩ := far_small hO hpO
    refine ⟨max ρ 1, by positivity, ?_⟩
    rintro p ⟨hp, hd⟩
    obtain ⟨z, hz, rfl⟩ := hp
    exact h2 ⟨h3 (pt_far.2 ((le_max_left _ _).trans_lt (pt_far.1 hd))), mem_half.2 hz⟩

/-- **Over a good point the factor has one point.** -/
theorem fibre (H : Hold B f G φ) {y y' : Sph} (hp : φ y ∈ Good φ) (hy : y ∈ closure half) (hy' : y' ∈ closure half)
    (e : φ y' = φ y) : y' = y := by
  have hout : ∀ z ∈ half, φ z ≠ φ y := by
    intro z hz e'
    have h1 := hp.2.1
    rw [← e'] at h1
    exact h1 (H.sem.up hz)
  have hn : y ∉ half := fun h => hout y h rfl
  have hn' : y' ∉ half := fun h => hout y' h e
  by_cases hpp : φ y = pole
  · rw [H.inner.pole_only hy hpp, H.inner.pole_only hy' (e.trans hpp)]
  rcases closed_cases hy with h | h | ⟨x, rfl⟩
  · exact absurd h hn
  · rw [h, H.top] at hpp; exact absurd rfl hpp
  rcases closed_cases hy' with h | h | ⟨x', rfl⟩
  · exact absurd h hn'
  · rw [← e, h, H.top] at hpp; exact absurd rfl hpp
  refine congrArg realPt (single H.sem (p := φ (realPt x)) (by rintro ⟨z, hz, e'⟩; exact hout z hz e')
    (by rw [H.top]; exact Ne.symm hpp) (fun O hO hpO => ?_) e rfl)
  obtain ⟨S, -, s2, -, s4, s5⟩ := exists_nested hp.1
  obtain ⟨n, hn⟩ := s5 (O ∩ φ '' half) (inter_mem (nhdsWithin_le_nhds (hO.mem_nhds hpO)) hp.2.2)
  obtain ⟨O', hO', hpO', h2⟩ := mem_nhdsWithin.1 (s4 n)
  exact ⟨O', hO', hpO', fun u hu v hv h3 h4 => ⟨S n, (s2 n).isPreconnected, fun z hz => (hn hz).2, fun z hz => (hn hz).1,
    h2 ⟨h3, H.sem.up hu⟩, h2 ⟨h4, H.sem.up hv⟩⟩⟩

/-- The points with good values, on the line. -/
def _root_.IGBlueprint.Lib.N77_3Fin.Sup.QQ (φ : SphereMap) : Set ℝ := {x | φ (realPt x) ∈ Good φ}

theorem QQ_open (H : Hold B f G φ) : IsOpen (QQ φ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hc : ContinuousAt (fun x : ℝ => φ (realPt x)) x := (H.sem.cont.comp_continuous
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal) realPt_mem).continuousAt
  have h1 : ∀ᶠ p' in 𝓝 (φ (realPt x)), p' ∈ half → p' ∈ φ '' half := by
    have h2 := hx.2.2
    rw [eventually_nhdsWithin_iff] at h2; exact h2
  filter_upwards [hc.eventually (good_near hx), hc.eventually h1] with y hy hy'
  exact hy (H.sem.maps (realPt_mem y)) fun h => H.out (realPt_mem y) (realPt_not_half y) (hy' h)

theorem flk_QQ (H : Hold B f G φ) {x : ℝ} (hx : realPt x ∈ Flk B) : x ∈ QQ φ := H.good hx

theorem QQ_real (H : Hold B f G φ) {x : ℝ} (hx : x ∈ QQ φ) : ∃ t, φ (realPt x) = realPt t := by
  rcases closed_cases hx.1 with h | h | h
  · exact absurd h hx.2.1
  · exact absurd (H.inner.pole_only (realPt_mem x) h) (OnePoint.coe_ne_infty _)
  · exact h

/-- **The factor after an embedding which stays in the good part** is an embedding. -/
theorem emb (H : Hold B f G φ) {h : SphereMap} (hh : N7_3Fin.Emb h) (hq : ∀ x y : ℝ, h (realPt x) = realPt y → y ∈ QQ φ) :
    N7_3Fin.Emb (φ ∘ h) where
  cont := H.sem.cont.comp hh.cont hh.maps
  inf := by show φ (h pole) = _; rw [hh.inf, H.top]
  up := H.sem.up.comp hh.up
  diff := by
    have hm : ∀ z ∈ IGBlueprint.H, h (pt z) = pt (localCoord h z) ∧ localCoord h z ∈ IGBlueprint.H := fun z hz => by
      obtain ⟨w, hw, e⟩ := hh.up (mem_half.2 hz)
      have : localCoord h z = w := by show value (h (pt z)) = w; rw [← e]; rfl
      rw [this]; exact ⟨e.symm, hw⟩
    refine (H.sem.diff.comp hh.diff fun z hz => (hm z hz).2).congr fun z hz => ?_
    show value (φ (h (pt z))) = value (φ (pt (localCoord h z)))
    rw [(hm z hz).1]
  inj := by
    have key : ∀ x ∈ closure half, h x ∈ half ∨ φ (h x) ∈ Good φ := fun x hx => by
      rcases closed_cases (hh.maps hx) with h1 | h1 | ⟨y, h1⟩
      · exact .inl h1
      · rw [h1]; exact .inr (H.good H.flp)
      · rcases closed_cases hx with h2 | h2 | ⟨x', rfl⟩
        · exact .inl (hh.up h2)
        · rw [h2, hh.inf]; exact .inr (H.good H.flp)
        · right; rw [h1]; exact hq x' y h1
    intro x hx y hy e
    refine hh.inj hx hy ?_
    rcases key x hx with h1 | h1
    · rcases key y hy with h2 | h2
      · exact H.sem.injh h1 h2 e
      · exact H.fibre h2 (hh.maps hy) (hh.maps hx) e
    · exact (H.fibre h1 (hh.maps hx) (hh.maps hy) (Eq.symm e)).symm

end Hold

end IGBlueprint.Lib.N77_3Fin.Sup
