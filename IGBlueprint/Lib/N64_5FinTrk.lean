import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N60_4FinSuf

/-!
# Node 64.5: a walk which runs along the image of another walk

`Trk F c u v d u' v' χ`: on `[u,v]` the image of `c` under `F` is `d` on `[u',v']`, with the change of clock `χ`. Pieces, images and joins of
curves give such relations (`of_rest`, `inv_rest`, `of_map`, `of_join`), they compose (`comp`) and restrict (`sub`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin (Rest exists_rest simple_move)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1)

local notation "I" => unitInterval

structure Trk (F : SphereMap) (c : Curve) (u v : ℝ) (d : Curve) (u' v' : ℝ) (χ : ℝ → ℝ) : Prop where
  lt : u < v
  hu : u ∈ I
  hv : v ∈ I
  hu' : u' ∈ I
  hv' : v' ∈ I
  cont : ContinuousOn χ (Icc u v)
  mono : StrictMonoOn χ (Icc u v)
  left : χ u = u'
  right : χ v = v'
  run : ∀ t ∈ Icc u v, d.run (χ t) = F (c.run t)

namespace Trk

variable {F G : SphereMap} {c d e : Curve} {u v u' v' u'' v'' : ℝ} {χ ψ : ℝ → ℝ}

section
variable (h : Trk F c u v d u' v' χ)
include h

theorem mL : u ∈ Icc u v := ⟨le_rfl, h.lt.le⟩
theorem mR : v ∈ Icc u v := ⟨h.lt.le, le_rfl⟩
theorem inI {t : ℝ} (ht : t ∈ Icc u v) : t ∈ I := ⟨h.hu.1.trans ht.1, ht.2.trans h.hv.2⟩

theorem maps {t : ℝ} (ht : t ∈ Icc u v) : χ t ∈ Icc u' v' :=
  ⟨h.left ▸ h.mono.monotoneOn h.mL ht ht.1, h.right ▸ h.mono.monotoneOn ht h.mR ht.2⟩

theorem mapsO {t : ℝ} (ht : t ∈ Ioo u v) : χ t ∈ Ioo u' v' :=
  ⟨h.left ▸ h.mono h.mL (Ioo_subset_Icc_self ht) ht.1, h.right ▸ h.mono (Ioo_subset_Icc_self ht) h.mR ht.2⟩

theorem lt' : u' < v' := by rw [← h.left, ← h.right]; exact h.mono h.mL h.mR h.lt

theorem inI' {t : ℝ} (ht : t ∈ Icc u' v') : t ∈ I := ⟨h.hu'.1.trans ht.1, ht.2.trans h.hv'.2⟩

theorem mem {t : ℝ} (ht : t ∈ Icc u v) : χ t ∈ I := h.inI' (h.maps ht)

theorem surj {r : ℝ} (hr : r ∈ Icc u' v') : ∃ t ∈ Icc u v, χ t = r :=
  intermediate_value_Icc h.lt.le h.cont (by rw [h.left, h.right]; exact hr)

theorem surjO {r : ℝ} (hr : r ∈ Ioo u' v') : ∃ t ∈ Ioo u v, χ t = r := by
  obtain ⟨t, ht, e⟩ := h.surj (Ioo_subset_Icc_self hr)
  refine ⟨t, ⟨ht.1.lt_of_ne fun e' => ?_, ht.2.lt_of_ne fun e' => ?_⟩, e⟩
  · rw [← e, ← e', h.left] at hr; exact lt_irrefl _ hr.1
  · rw [← e, e', h.right] at hr; exact lt_irrefl _ hr.2

theorem lt_iff {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : χ x < χ y ↔ x < y := h.mono.lt_iff_lt hx hy
theorem le_iff {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) : χ x ≤ χ y ↔ x ≤ y := h.mono.le_iff_le hx hy

theorem runL : d.run u' = F (c.run u) := by rw [← h.left]; exact h.run _ h.mL
theorem runR : d.run v' = F (c.run v) := by rw [← h.right]; exact h.run _ h.mR

/-- A smaller piece. -/
theorem sub {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x < y) : Trk F c x y d (χ x) (χ y) χ :=
  ⟨hxy, h.inI hx, h.inI hy, h.mem hx, h.mem hy, h.cont.mono (Icc_subset_Icc hx.1 hy.2), h.mono.mono (Icc_subset_Icc hx.1 hy.2), rfl, rfl,
    fun t ht => h.run t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩⟩

/-- The image of the open piece. -/
theorem image : d.run '' Ioo u' v' = F '' (c.run '' Ioo u v) := by
  rw [image_image]
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := h.surjO hr
    exact ⟨t, ht, (h.run t (Ioo_subset_Icc_self ht)).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, h.mapsO ht, h.run t (Ioo_subset_Icc_self ht)⟩

theorem imageC : d.run '' Icc u' v' = F '' (c.run '' Icc u v) := by
  rw [image_image]
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨t, ht, rfl⟩ := h.surj hr
    exact ⟨t, ht, (h.run t ht).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, h.maps ht, h.run t ht⟩

theorem comp (h' : Trk G d u' v' e u'' v'' ψ) : Trk (G ∘ F) c u v e u'' v'' (ψ ∘ χ) :=
  ⟨h.lt, h.hu, h.hv, h'.hu', h'.hv', h'.cont.comp h.cont fun _ ht => h.maps ht, fun _ hx _ hy hxy => h'.mono (h.maps hx) (h.maps hy) (h.mono hx hy hxy),
    by rw [Function.comp, h.left, h'.left], by rw [Function.comp, h.right, h'.right],
    fun t ht => by rw [Function.comp, h'.run _ (h.maps ht), h.run t ht]; rfl⟩

theorem congr (hG : ∀ t ∈ Icc u v, F (c.run t) = G (c.run t)) : Trk G c u v d u' v' χ :=
  { h with run := fun t ht => (h.run t ht).trans (hG t ht) }

end

theorem of_rest {τ : ℝ → ℝ} (h : Rest c d u v τ) : Trk id c u v d 0 1 τ :=
  ⟨h.lt, h.ha, h.hb, mem0, mem1, h.cont, h.mono, h.zero, h.one, h.run⟩

/-- The inverse of a strictly increasing change of clock. -/
theorem inv (h : Trk id c u v d u' v' χ) : ∃ ψ, Trk id d u' v' c u v ψ := by
  have hex : ∀ r ∈ Icc u' v', ∃ t ∈ Icc u v, χ t = r := fun r hr => h.surj hr
  choose! ψ h1 h2 using hex
  have hm : StrictMonoOn ψ (Icc u' v') := fun x hx y hy hxy => (h.lt_iff (h1 x hx) (h1 y hy)).1 (by rw [h2 x hx, h2 y hy]; exact hxy)
  have hsub : SurjOn ψ (Icc u' v') (Icc u v) := fun t ht =>
    ⟨χ t, h.maps ht, h.mono.injOn (h1 _ (h.maps ht)) ht (h2 _ (h.maps ht))⟩
  refine ⟨ψ, h.lt', h.hu', h.hv', h.hu, h.hv, ?_, hm, ?_, ?_, fun t ht => ?_⟩
  · refine continuousOn_iff_isClosed.2 fun T hT => ⟨χ '' (Icc u v ∩ T), ((isCompact_Icc.inter_right hT).image_of_continuousOn
      (h.cont.mono inter_subset_left)).isClosed, ?_⟩
    ext r
    constructor
    · rintro ⟨h3, hr⟩
      exact ⟨⟨ψ r, ⟨h1 r hr, h3⟩, h2 r hr⟩, hr⟩
    · rintro ⟨⟨t, ⟨ht, htT⟩, rfl⟩, hr⟩
      refine ⟨?_, hr⟩
      show ψ (χ t) ∈ T
      rwa [h.mono.injOn (h1 _ hr) ht (h2 _ hr)]
  · refine h.mono.injOn (h1 _ ⟨le_rfl, h.lt'.le⟩) h.mL ?_
    rw [h2 _ ⟨le_rfl, h.lt'.le⟩, h.left]
  · refine h.mono.injOn (h1 _ ⟨h.lt'.le, le_rfl⟩) h.mR ?_
    rw [h2 _ ⟨h.lt'.le, le_rfl⟩, h.right]
  · have := h.run _ (h1 t ht)
    rw [h2 t ht] at this; exact this.symm

/-- A piece of a simple curve. -/
theorem of_part {c : Curve} (hc : c.Simple) {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) : ∃ χ, Trk id c u v (c.part u v) 0 1 χ := by
  obtain ⟨τ, h⟩ := exists_rest (simple_move hc) hu hv huv
  exact ⟨τ, of_rest h⟩

/-- The image of a curve. -/
theorem of_map {c : Curve} (hc : c.Simple) {F : SphereMap} (hF : ContinuousOn F c.trace) (hi : InjOn F c.trace) :
    ∃ χ, Trk F c 0 1 (c.map F) 0 1 χ := by
  have h1 : ContinuousOn c.run I := (N17_2Window.continuous_run c).continuousOn
  have h2 : ContinuousOn (fun t => F (c.run t)) I := hF.comp h1 fun t ht => ⟨t, ht, rfl⟩
  have h3 : InjOn (fun t => F (c.run t)) I := fun x hx y hy e => hc hx hy (hi ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ e)
  have h4 : c.map F = Curve.ofFun fun t => F (c.run t) := by
    conv_lhs => rw [← N62_7Fin.ofFun_run c]
    exact N62_7Fin.map_ofFun h1 h2
  obtain ⟨φ, hφ⟩ := N43_4Fin.exists_clock_inj h2 h3
  refine ⟨φ, zero_lt_one, mem0, mem1, mem0, mem1, hφ.cont.continuousOn, hφ.strict h3, hφ.zero, hφ.one, fun t ht => ?_⟩
  rw [h4]; exact hφ.run t ht

/-- The two pieces of a simple join. -/
theorem of_join {a b : Curve} (hab : a.finish = b.start) (ha : a.start ≠ a.finish) (hb : b.start ≠ b.finish) (hs : (a.join b).Simple) :
    ∃ p ∈ Ioo (0 : ℝ) 1, ∃ χ ψ, Trk id a 0 1 (a.join b) 0 p χ ∧ Trk id b 0 1 (a.join b) p 1 ψ := by
  obtain ⟨p, hp0, hp1, e1, e2⟩ := N1_1J.join_parts hab ⟨1, ⟨zero_le_one, le_rfl⟩, ha.symm⟩ hb
  have hp : p ∈ I := ⟨hp0.le, hp1.le⟩
  obtain ⟨_, h1⟩ := of_part hs mem0 hp hp0
  obtain ⟨_, h2⟩ := of_part hs hp mem1 hp1
  rw [e1] at h1
  rw [e2] at h2
  obtain ⟨χ, h1⟩ := h1.inv
  obtain ⟨ψ, h2⟩ := h2.inv
  exact ⟨p, ⟨hp0, hp1⟩, χ, ψ, h1, h2⟩

end Trk

/-! ### Points of a simple walk -/

variable {c : Curve} {u v : ℝ}

theorem run_ne (hc : c.Simple) (hu : u ∈ I) (hv : v ∈ I) (h : u ≠ v) : c.run u ≠ c.run v := fun e => h (hc hu hv e)

theorem mem_run_Icc (hc : c.Simple) (hu : u ∈ I) (hv : v ∈ I) {t : ℝ} (ht : t ∈ I) : c.run t ∈ c.run '' Icc u v ↔ t ∈ Icc u v := by
  constructor
  · rintro ⟨r, hr, e⟩
    rwa [← hc ⟨hu.1.trans hr.1, hr.2.trans hv.2⟩ ht e]
  · exact fun h => ⟨t, h, rfl⟩

theorem mem_run_Ioo (hc : c.Simple) (hu : u ∈ I) (hv : v ∈ I) {t : ℝ} (ht : t ∈ I) : c.run t ∈ c.run '' Ioo u v ↔ t ∈ Ioo u v := by
  constructor
  · rintro ⟨r, hr, e⟩
    rwa [← hc ⟨hu.1.trans hr.1.le, hr.2.le.trans hv.2⟩ ht e]
  · exact fun h => ⟨t, h, rfl⟩

theorem closed_run (c : Curve) (u v : ℝ) : IsClosed (c.run '' Icc u v) :=
  (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed

theorem conn_run (c : Curve) (u v : ℝ) : IsPreconnected (c.run '' Icc u v) :=
  isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn

end IGBlueprint.Lib.N64_5Fin
