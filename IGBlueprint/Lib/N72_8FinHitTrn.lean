import IGBlueprint.Lib.N72_8FinGorDefs
import IGBlueprint.Lib.N47_2FinPasClk

/-!
# Node 72.8, `HitStep`: two simple curves with a common start

`Tc A B u e`: the curve `A` until the time `u` is the curve `B` until the time `e`. `tc_down`: earlier times correspond too. `lands`, `lineAt`, `accAt`: the arrival at a point is
the same for both curves. `rst_of`: a restart of `B` is a restart of `A`, for the common piece only.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample)
open QuantumZipper (Hbar)

variable {A B : Curve} {o v u e u₂ e₂ : ℝ}

/-- Corresponding times of two curves with a common start. -/
structure Tc (A B : Curve) (u e : ℝ) : Prop where
  hu : u ∈ Icc (0 : ℝ) 1
  he : e ∈ Icc (0 : ℝ) 1
  eq : A.part 0 u = B.part 0 e

namespace Tc

theorem symm (h : Tc A B u e) : Tc B A e u := ⟨h.he, h.hu, h.eq.symm⟩

theorem run (h : Tc A B u e) : A.run u = B.run e := (arc_run h.eq).2

theorem image (h : Tc A B u e) : A.run '' Icc 0 u = B.run '' Icc 0 e := arc_image le_rfl h.hu.1 h.hu.2 le_rfl h.he.1 h.he.2 h.eq

theorem zero (h : Tc A B u e) : Tc A B 0 0 := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, arc_point (arc_run h.eq).1⟩

/-- Later times correspond to later times. -/
theorem le (hA : A.Simple) (h : Tc A B u e) (h' : Tc A B u₂ e₂) (hle : e ≤ e₂) : u ≤ u₂ := by
  have h1 : A.run u ∈ A.run '' Icc 0 u₂ := by
    rw [h'.image, h.run]; exact ⟨e, ⟨h.he.1, hle⟩, rfl⟩
  obtain ⟨z, hz, h2⟩ := h1
  rw [← hA ⟨hz.1, hz.2.trans h'.hu.2⟩ h.hu h2]; exact hz.2

theorem lt (hB : B.Simple) (h : Tc A B u e) (h' : Tc A B u₂ e₂) (hlt : e < e₂) : u < u₂ := by
  by_contra hc
  exact absurd (le hB h'.symm h.symm (not_lt.1 hc)) (not_le.2 hlt)

/-- Earlier times correspond. -/
theorem down (hA : A.Simple) (hB : B.Simple) (h : Tc A B o v) {c : ℝ} (hc : c ∈ Icc 0 v) : ∃ c' ∈ Icc 0 o, Tc A B c' c := by
  rcases hc.2.eq_or_lt with rfl | hcv
  · exact ⟨o, ⟨h.hu.1, le_rfl⟩, h⟩
  rcases hc.1.eq_or_lt with rfl | hc0
  · exact ⟨0, ⟨le_rfl, h.hu.1⟩, h.zero⟩
  have ho : 0 < o := h.zero.lt hB h (hc0.trans hcv)
  obtain ⟨c', hc', h1, -, h2⟩ := arc_cut hA hB le_rfl ho h.hu.2 le_rfl (hc0.trans hcv) h.he.2 h.eq ⟨hc.1, hcv⟩
  exact ⟨c', ⟨hc'.1, hc'.2.le⟩, ⟨hc'.1, hc'.2.le.trans h.hu.2⟩, ⟨hc.1, hcv.le.trans h.he.2⟩, (h2 hc0).2⟩

/-- The pieces between corresponding times are the same. -/
theorem piece (hA : A.Simple) (hB : B.Simple) (h : Tc A B u e) (h' : Tc A B u₂ e₂) (hlt : e < e₂) : A.part u u₂ = B.part e e₂ := by
  refine arc_eq hA hB h.hu.1 (h.lt hB h' hlt) h'.hu.2 h.he.1 hlt h'.he.2 h.run ?_
  ext p; constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', h1⟩ := h'.symm.down hB hA (c := z) ⟨h.hu.1.trans hz.1, hz.2⟩
    exact ⟨z', ⟨h1.le hB h.symm |> fun f => (h.symm.le hB h1 hz.1), hz'.2⟩, h1.run⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', h1⟩ := h'.down hA hB (c := z) ⟨h.he.1.trans hz.1, hz.2⟩
    exact ⟨z', ⟨h.le hA h1 hz.1, hz'.2⟩, h1.run⟩

/-- A common piece after corresponding times. -/
theorem up (hA : A.Simple) (hB : B.Simple) (h : Tc A B u e) (hu : u < u₂) (hu₂ : u₂ ≤ 1) (he : e < e₂) (he₂ : e₂ ≤ 1) (h' : A.part u u₂ = B.part e e₂) :
    Tc A B u₂ e₂ := by
  refine ⟨⟨h.hu.1.trans hu.le, hu₂⟩, ⟨h.he.1.trans he.le, he₂⟩, ?_⟩
  refine arc_eq hA hB le_rfl (h.hu.1.trans_lt hu) hu₂ le_rfl (h.he.1.trans_lt he) he₂ (arc_run h.eq).1 ?_
  rw [← Icc_union_Icc_eq_Icc h.hu.1 hu.le, ← Icc_union_Icc_eq_Icc h.he.1 he.le, image_union, image_union, h.image,
    arc_image h.hu.1 hu.le hu₂ h.he.1 he.le he₂ h']

theorem lands (hA : A.Simple) (hB : B.Simple) (h : Tc A B o v) (hl : LandsAt B v) : LandsAt A o := by
  rw [landsAt_iff hB h.he.2] at hl
  obtain ⟨a, ha, h1⟩ := hl
  obtain ⟨a', ha', h2⟩ := h.down hA hB (c := a) ⟨ha.1, ha.2.le⟩
  refine (landsAt_iff hA h.hu.2).2 ⟨a', ⟨ha'.1, h2.lt hB h ha.2⟩, fun z hz => ?_⟩
  obtain ⟨z', hz', h3⟩ := h.symm.down hB hA (c := z) ⟨ha'.1.trans hz.1.le, hz.2.le⟩
  rw [← h3.run]
  exact h1 z' ⟨h2.symm.lt hA h3 hz.1, h3.lt hA h.symm hz.2⟩

theorem lineAt (hA : A.Simple) (hB : B.Simple) (h : Tc A B o v) {r y : ℝ} (hl : LineAt B r v y) : LineAt A r o y := by
  obtain ⟨a, ha, h1⟩ := hl
  obtain ⟨a', ha', h2⟩ := h.down hA hB (c := a) ⟨ha.1, ha.2.le⟩
  refine ⟨a', ⟨ha'.1, h2.lt hB h ha.2⟩, fun z hz => ?_⟩
  obtain ⟨z', hz', h3⟩ := h.symm.down hB hA (c := z) ⟨ha'.1.trans hz.1.le, hz.2.le⟩
  rw [← h3.run]
  exact h1 z' ⟨h2.symm.lt hA h3 hz.1, h3.lt hA h.symm hz.2⟩

theorem accAt (hA : A.Simple) (hB : B.Simple) (h : Tc A B o v) (h0 : 0 < v) (hl : AccAt B v) : AccAt A o := by
  intro a ha
  have ho : 0 < o := h.zero.lt hB h h0
  obtain ⟨a', ha', h2⟩ := h.symm.down hB hA (c := max a 0) ⟨le_max_right _ _, (max_lt ha ho).le⟩
  obtain ⟨z, hz, h3, x, hx⟩ := hl a' (h2.lt hA h.symm (max_lt ha ho))
  obtain ⟨z', hz', h4⟩ := h.down hA hB (c := z) ⟨ha'.1.trans hz.1.le, hz.2.le⟩
  exact ⟨z', ⟨(le_max_left _ _).trans_lt (h2.symm.lt hB h4 hz.1), h4.lt hB h hz.2⟩, h4.lands hA hB h3, x, h4.run.trans hx⟩

theorem seen_eq (h : Tc A B o v) (S : Curve) : seen S A o = seen S B v := by
  unfold seen; rw [h.eq]

end Tc

/-- **A piece of the image of a curve** is the image of a piece. -/
theorem map_cut {c : Curve} {F : SphereMap} (hc : ContinuousOn F c.trace) (hi : InjOn F c.trace) (_ : (c.map F).Simple) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    ∃ s ∈ Ioc (0 : ℝ) 1, (c.part 0 s).map F = (c.map F).part 0 a := by
  obtain ⟨σ, hσ⟩ := N47_2Fin.exists_seen hc hi
  obtain ⟨s, hs, rfl⟩ := hσ.surj ⟨ha.1.le, ha.2⟩
  have hs0 : 0 < s := hs.1.lt_of_ne fun e => by rw [← e, hσ.zero] at ha; exact lt_irrefl _ ha.1
  have hsub : Icc 0 s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs.2
  refine ⟨s, ⟨hs0, hs.2⟩, ?_⟩
  have h1 := N47_2Fin.part_of (d := c.map F) (G := F ∘ c.run) (σ := σ) hs.1 hσ.cont.continuousOn (hσ.mono.monotoneOn.mono hsub) fun t ht => hσ.run t (hsub ht)
  rw [hσ.zero] at h1
  rw [h1]
  refine N47_2Fin.map_ofFun ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn (hc.mono ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact mem_image_of_mem _ (hsub (N47_2Fin.aff_mem hs.1 ht))

variable {C : Set Sample} {k : ℝ} {b : Steps} {g : HField} {σ : Side} {x p q : ℝ}

/-- **A restart of `B` is a restart of `A`**, for the common piece. -/
theorem rst_of (hA : A.Simple) (hB : B.Simple) (h : Tc A B u e) (h' : Tc A B u₂ e₂) (hlt : e < e₂) (hp : e₂ ≤ p) (hp1 : p ≤ 1)
    (hR : Restart C k b g 0 stem0 B σ e x p) : Rst C k b g A σ u x u₂ := by
  obtain ⟨f, θ, w, c, G, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hR
  have hs := arc_simple hB h.he.1 (hlt.trans_le hp) hp1
  obtain ⟨φ, hφ⟩ := part_param hB h.he.1 (hlt.trans_le hp) hp1
  obtain ⟨a, ha, hφa⟩ := hφ.surj ⟨hlt.le, hp⟩
  have ha0 : 0 < a := ha.1.lt_of_ne fun e => by rw [← e, hφ.zero] at hφa; exact hlt.ne hφa
  have h11 := hφ.part hB hs h.he.1 hp1 le_rfl ha0 ha.2
  rw [hφ.zero, hφa] at h11
  rw [← h9] at hs
  obtain ⟨s₁, hs₁, h12⟩ := map_cut (h7.mono h5) h8 hs ⟨ha0, ha.2⟩
  refine ⟨f, θ, w, c, G, F, s₁, ?_, h2, h3, h4, h5, h6, h7, h8, hs₁, ?_, ?_⟩
  · rw [h.seen_eq]; exact h1
  · rw [h12, h9, h11, h.piece hA hB h' hlt]
  · rw [h.seen_eq]; exact h10

/-- The restart in a smaller carrier. -/
theorem restart_mono {C' : Set Sample} (hC : C ⊆ C') {r : ℝ} {S : Curve} (hR : Restart C k b g r S A σ u x q) : Restart C' k b g r S A σ u x q := by
  obtain ⟨f, θ, w, c, G, F, h1, h2, h3⟩ := hR
  exact ⟨f, θ, w, c, G, F, h1, hC h2, h3⟩

theorem rst_mono {C' : Set Sample} (hC : C ⊆ C') (hR : Rst C k b g A σ u x q) : Rst C' k b g A σ u x q := by
  obtain ⟨f, θ, w, c, G, F, s₁, h1, h2, h3⟩ := hR
  exact ⟨f, θ, w, c, G, F, s₁, h1, hC h2, h3⟩

theorem hit_mono {C' : Set Sample} (hC : C ⊆ C') {θ y : ℝ} (h : Hit C k θ b g A σ o y) : Hit C' k θ b g A σ o y := by
  refine ⟨h.arr, h.go.imp id ?_⟩
  rintro ⟨h1, q, hq, h2, h3⟩
  refine ⟨h1, q, hq, fun h => rst_mono hC (h2 h), fun h => (h3 h).imp id ?_⟩
  rintro ⟨a, ha, h4⟩
  exact ⟨a, ha, fun u hu hl x hx => rst_mono hC (h4 u hu hl x hx)⟩

end IGBlueprint.Lib.N72_8Fin
