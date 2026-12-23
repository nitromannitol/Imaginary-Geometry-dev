import IGBlueprint.Lib.N64_8FinDefs
import IGBlueprint.Lib.N48_3FinCur
import IGBlueprint.Lib.N38_1FinRef

/-!
# Node 64.8: one disk of the band, in the chart of the disk

`Box`: what is used of one disk `U` with its strip chart `F` and of the path `X` of the lift. `et`: the path in the half-plane. `Kt`: its past.
`region`: the region of the exit off the past is the image of the complement of the filling.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N64_8Fin

open IGBlueprint IGBlueprint.Lib InteractingSLE
open IGBlueprint.Lib.N9_4Fin (mem_shut)

local notation "I" => unitInterval

/-- One disk `U` of the band, its chart `F`, and the path `X` on `[a, b]`. -/
structure Box (u : ℂ) (r : Radial) (X : ℝ → Sph) (U : Region) (F : SphereMap) (a b : ℝ) : Prop where
  hu : u ∈ H
  whole : N47_2Fin.Whole r
  gen : N23_1Fin.AllGen r.W
  start : r.W 0 = 2 * u.arg
  run : X = (N57_2Fin.liftC r).run
  ha : 0 ≤ a
  hab : a < b
  hb : b ≤ 1
  strip : StripChart F U (X a) (X b)
  sub : U ⊆ half
  enter : ∀ t ∈ I, X t = X a → t = a
  leave : ∀ t ∈ I, X t = X b → t = b
  mem : ∀ t ∈ Icc a b, X t ∈ closure U
  front : frontier U ⊆ X '' Icc a b
  inside : ∀ t ∈ I, X t ∈ U → t ∈ Icc a b
  inj : ∀ z ∈ U, ∀ t ∈ I, coverIn u z = coverIn u (X t) → X t = z
  injU : InjOn (coverIn u) U
  cont : ContinuousOn (coverIn u) (closure U)
  ord : ∀ t ∈ Ico a b, {x : ℝ | F (realPt x) ∈ X '' Icc a t}.OrdConnected
  dense : ∀ s t, a ≤ s → s < t → t ≤ b → ∃ x ∈ Ioo s t, X x ∈ U

/-- The path in the half-plane. -/
def et (F : SphereMap) (X : ℝ → Sph) (t : ℝ) : ℂ := value (InverseOn F (closure half) (X t))
/-- The past in the half-plane. -/
def Kt (F : SphereMap) (X : ℝ → Sph) (a t : ℝ) : Set ℂ := et F X '' Icc a t

theorem fin_pt {p : Sph} (h : p ≠ pole) : pt (value p) = p := by
  induction p using OnePoint.rec with
  | infty => exact absurd rfl h
  | coe z => rfl

namespace Box

variable {u : ℂ} {r : Radial} {X : ℝ → Sph} {U : Region} {F : SphereMap} {a b t : ℝ} (h : Box u r X U F a b)
include h

theorem sI (ht : t ∈ Icc a b) : t ∈ I := ⟨h.ha.trans ht.1, ht.2.trans h.hb⟩
theorem Xc : Continuous X := by rw [h.run]; exact N59_2Fin.continuous_run _
theorem Fc : ContinuousOn F (closure half) := h.strip.1.1.2
theorem F0 : F (pt 0) = X a := h.strip.1.2.1
theorem F1 : F pole = X b := h.strip.1.2.2
theorem Ui : U = F '' half := (N38_1Fin.frontier_strip h.strip).2.2
theorem Ucl : closure U = F '' closure half := (N38_1Fin.frontier_strip h.strip).2.1
theorem Ufr : frontier U = F '' frontier half := (N38_1Fin.frontier_strip h.strip).1

theorem inv_cont : ContinuousOn (InverseOn F (closure half)) (closure U) := by
  rw [h.Ucl]; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact h.Fc h.strip.2

theorem inv_spec {z : Sph} (hz : z ∈ closure U) : InverseOn F (closure half) z ∈ closure half ∧ F (InverseOn F (closure half) z) = z :=
  N14_1.inverseOn_spec (f := F) (K := closure half) (by rw [← h.Ucl]; exact hz)

theorem inv_F {p : Sph} (hp : p ∈ closure half) : InverseOn F (closure half) (F p) = p := by
  obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := F) (K := closure half) ⟨p, hp, rfl⟩
  exact h.strip.2 h1 hp h2

theorem inv_ne (ht : t ∈ Ico a b) : InverseOn F (closure half) (X t) ≠ pole := fun e => by
  have h1 := (h.inv_spec (h.mem t ⟨ht.1, ht.2.le⟩)).2
  rw [e, h.F1] at h1
  exact ht.2.ne (h.leave t (h.sI ⟨ht.1, ht.2.le⟩) h1.symm)

theorem et_pt (ht : t ∈ Ico a b) : pt (et F X t) = InverseOn F (closure half) (X t) := fin_pt (h.inv_ne ht)

theorem et_mem (ht : t ∈ Ico a b) : pt (et F X t) ∈ closure half := by rw [h.et_pt ht]; exact (h.inv_spec (h.mem t ⟨ht.1, ht.2.le⟩)).1

theorem et_im (ht : t ∈ Ico a b) : 0 ≤ (et F X t).im := mem_shut.1 (h.et_mem ht)

theorem F_et (ht : t ∈ Ico a b) : F (pt (et F X t)) = X t := by rw [h.et_pt ht]; exact (h.inv_spec (h.mem t ⟨ht.1, ht.2.le⟩)).2

theorem et_of {p : ℂ} (hp : 0 ≤ p.im) (ht : t ∈ Ico a b) (e : F (pt p) = X t) : et F X t = p :=
  OnePoint.coe_injective (h.strip.2 (h.et_mem ht) (mem_shut.2 hp) ((h.F_et ht).trans e.symm))

theorem et_a : et F X a = 0 := h.et_of (by simp) ⟨le_rfl, h.hab⟩ h.F0

theorem inU (ht : t ∈ Ico a b) : X t ∈ U ↔ 0 < (et F X t).im := by
  constructor
  · intro h1
    rw [h.Ui] at h1
    obtain ⟨_, ⟨p, hp, rfl⟩, e⟩ := h1
    rw [h.et_of (le_of_lt hp) ht e]; exact hp
  · intro h1
    rw [h.Ui]
    exact ⟨_, ⟨_, h1, rfl⟩, h.F_et ht⟩

theorem inv_run_cont : ContinuousOn (fun t => InverseOn F (closure half) (X t)) (Icc a b) :=
  h.inv_cont.comp h.Xc.continuousOn h.mem

theorem et_cont : ContinuousOn (et F X) (Ico a b) := by
  have h1 : ContinuousOn (fun t => pt (et F X t)) (Ico a b) :=
    (h.inv_run_cont.mono Ico_subset_Icc_self).congr fun t ht => h.et_pt ht
  exact fun t ht => (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 (h1 t ht)

theorem et_lim : Tendsto (fun t => ‖et F X t‖) (𝓝[Ico a b] b) atTop := by
  have h1 : Tendsto (fun t => InverseOn F (closure half) (X t)) (𝓝[Ico a b] b) (𝓝 pole) := by
    have := (h.inv_run_cont b ⟨h.hab.le, le_rfl⟩).mono_left (nhdsWithin_mono b (show Ico a b ⊆ Icc a b from Ico_subset_Icc_self))
    dsimp only at this
    rwa [← h.F1, h.inv_F N17_2Chart.pole_mem] at this
  have h2 : Tendsto (fun t => pt (et F X t)) (𝓝[Ico a b] b) (𝓝 pole) :=
    h1.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht using (h.et_pt ht).symm)
  refine tendsto_atTop.2 fun M => ?_
  have hcl : IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 M) :=
    OnePoint.isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 M⟩
  have hmem : (((↑) : ℂ → OnePoint ℂ) '' closedBall 0 M)ᶜ ∈ 𝓝 pole := hcl.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  filter_upwards [h2 hmem] with t ht
  by_contra hn
  exact ht ⟨_, mem_closedBall_zero_iff.2 (not_le.1 hn).le, rfl⟩

theorem K_compact (ht : t ∈ Ico a b) : IsCompact (Kt F X a t) :=
  isCompact_Icc.image_of_continuousOn (h.et_cont.mono fun _ hx => ⟨hx.1, hx.2.trans_lt ht.2⟩)

theorem K_im (ht : t ∈ Ico a b) {z : ℂ} (hz : z ∈ Kt F X a t) : 0 ≤ z.im := by
  obtain ⟨s, hs, rfl⟩ := hz; exact h.et_im ⟨hs.1, hs.2.trans_lt ht.2⟩

/-- The past of the path is the image of the past in the half-plane. -/
theorem past (ht : t ∈ Ico a b) : X '' Icc a t = F '' (pt '' Kt F X a t) := by
  unfold Kt
  rw [image_image, image_image]
  exact image_congr fun s hs => (h.F_et ⟨hs.1, hs.2.trans_lt ht.2⟩).symm

theorem mem_K (ht : t ∈ Ico a b) {z : ℂ} (hz : 0 ≤ z.im) : z ∈ Kt F X a t ↔ F (pt z) ∈ X '' Icc a t := by
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, (h.F_et ⟨hs.1, hs.2.trans_lt ht.2⟩).symm⟩
  · rintro ⟨s, hs, e⟩; exact ⟨s, hs, h.et_of hz ⟨hs.1, hs.2.trans_lt ht.2⟩ e.symm⟩

omit h in
/-- An injective chart carries the region of the pole to the region of its image. -/
theorem region_map (hf : StripChart F U (F (pt 0)) (F pole)) {K : Set ℂ} (hK : IsCompact K) (hKi : ∀ z ∈ K, 0 ≤ z.im) :
    activeRegion U (F pole) (F '' (pt '' K)) = F '' activeRegion half pole (pt '' K) := by
  have hc : ContinuousOn F (closure half) := hf.1.1.2
  have hcg : ContinuousOn (InverseOn F (closure half)) (F '' closure half) := N14_1.continuousOn_inverseOn isClosed_closure.isCompact hc hf.2
  have hin : ∀ p ∈ closure half, InverseOn F (closure half) (F p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := N14_1.inverseOn_spec (f := F) (K := closure half) ⟨p, hp, rfl⟩
    exact hf.2 h1 hp h2
  have eU : U = F '' half := (N38_1Fin.frontier_strip hf).2.2
  have hKc : pt '' K ⊆ closure half := by rintro _ ⟨z, hz, rfl⟩; exact mem_shut.2 (hKi z hz)
  have hpl : (pole : Sph) ∈ closure half := N17_2Chart.pole_mem
  have h0 : pole ∉ pt '' K := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
  have h0' : F pole ∉ F '' (pt '' K) := fun ⟨w, hw, e⟩ => h0 (hf.2 (hKc hw) hpl e ▸ hw)
  have eS : F '' (half \ pt '' K) = U \ F '' (pt '' K) := by
    rw [eU]
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp.1, rfl⟩, fun ⟨q, hq, e⟩ => hp.2 (hf.2 (hKc hq) (subset_closure hp.1) e ▸ hq)⟩
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩; exact ⟨p, ⟨hp, fun hq => hn ⟨p, hq, rfl⟩⟩, rfl⟩
  have hsub : half \ pt '' K ⊆ closure half := fun x hx => subset_closure hx.1
  have key : ∀ p ∈ half \ pt '' K, F '' connectedComponentIn (half \ pt '' K) p = connectedComponentIn (U \ F '' (pt '' K)) (F p) := fun p hp => by
    rw [← eS]
    refine N49_3Fin.comp_image (g := InverseOn F (closure half)) (hc.mono hsub) (hcg.mono (image_mono hsub)) (mapsTo_image _ _) ?_
      (fun x hx => hin x (hsub hx)) ?_ hp
    · rintro _ ⟨x, hx, rfl⟩; rw [hin x (hsub hx)]; exact hx
    · rintro _ ⟨x, hx, rfl⟩; rw [hin x (hsub hx)]
  have hcl : ∀ p ∈ half \ pt '' K, (F pole ∈ closure (connectedComponentIn (U \ F '' (pt '' K)) (F p)) ↔
      pole ∈ closure (connectedComponentIn (half \ pt '' K) p)) := fun p hp => by
    rw [← key p hp]
    have hs : connectedComponentIn (half \ pt '' K) p ⊆ closure half := (connectedComponentIn_subset _ _).trans hsub
    constructor
    · intro h1
      have h2 := ((hcg _ ⟨pole, hpl, rfl⟩).mono (image_mono hs)).mem_closure_image h1
      rw [hin _ hpl, image_image] at h2
      refine closure_mono ?_ h2
      rintro _ ⟨x, hx, rfl⟩
      show InverseOn F (closure half) (F x) ∈ _
      rw [hin x (hs hx)]; exact hx
    · exact fun h1 => ((hc _ hpl).mono hs).mem_closure_image h1
  unfold activeRegion
  rw [ite_eq_right h0, ite_eq_right h0']
  ext y; constructor
  · rintro ⟨hy, hc'⟩
    obtain ⟨p, hp, rfl⟩ := eS.symm ▸ hy
    exact ⟨p, ⟨hp, (hcl p hp).1 hc'⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hc'⟩, rfl⟩
    exact ⟨eS ▸ mem_image_of_mem _ hp, (hcl p hp).2 hc'⟩

/-- **The region of the exit.** -/
theorem region (ht : t ∈ Ico a b) : activeRegion U (X b) (X '' Icc a t) = F '' (pt '' (H \ fillH (Kt F X a t))) := by
  have hf : StripChart F U (F (pt 0)) (F pole) := by rw [h.F0, h.F1]; exact h.strip
  rw [h.past ht, ← h.F1, region_map hf (h.K_compact ht) fun z hz => h.K_im ht hz, N48_3Fin.active_eq (h.K_compact ht)]

/-- The disk in the half-plane, and the projection. -/
def Qm (u : ℂ) (F : SphereMap) (z : ℂ) : Sph := coverIn u (F (pt z))

end Box

end IGBlueprint.Lib.N64_8Fin
