import IGBlueprint.Lib.N11_4TfeCore

/-! # Node 11.4, the third gate, `ReadStep`: the place of the gate

`Pic.seat`: a point of the domain near the end is joined to the near half of the gate off the two flanks, within the radius `R`. From the point go
straight to the end: outside the loop the outer part of the domain can end only on the gate, and the end itself does not belong to its boundary. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Tfe
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Tfr

namespace Pic
variable {C : Side → ℝ → Sph} {r : Side → ℝ} {N D₀ D : Set Sph} {f : SphereMap} {γ : Gate} {a b : ℝ → ℝ} {R ρ : ℝ} (P : Pic C r N D₀ D f γ a b R ρ)
include P

/-- A point of the arc near the end is over the open rectangle. -/
theorem arc_rect {p : Sph} (hp : p ∈ (f ∘ γ) '' transverse) (hn : ‖value p‖ < ρ) : p ∈ (f ∘ γ) '' rect := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← trans_eq hz] at hn ⊢
  rcases P.ring.mid_or hz.1.2 with h | ⟨s, h⟩
  · exact ⟨_, h, rfl⟩
  · exact absurd (P.railS s) (not_le.2 (by rwa [h] at hn))

/-- The way straight to the end. -/
def _root_.IGBlueprint.Lib.N11_4Tfe.ray (w : ℂ) (t : ℝ) : Sph := pt ((t : ℂ) * w)

omit P in
theorem ray_cont (w : ℂ) : Continuous (ray w) := OnePoint.continuous_coe.comp (Complex.continuous_ofReal.mul continuous_const)

omit P in
theorem ray_half {w : ℂ} (hw : 0 < w.im) {t : ℝ} (ht : 0 < t) : ray w t ∈ half := ⟨_, show 0 < ((t : ℂ) * w).im by simpa using mul_pos ht hw, rfl⟩

omit P in
theorem ray_norm {w : ℂ} (hw : ‖w‖ < ρ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖value (ray w t)‖ < ρ := by
  show ‖(t : ℂ) * w‖ < ρ
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw

/-- As long as it does not meet the gate it stays in the outer part. -/
theorem ray_out {w : ℂ} (hw : 0 < w.im) (hr : ‖w‖ < ρ) (h1 : ray w 1 ∈ Out f γ a b) {t₀ : ℝ} (h0 : 0 ≤ t₀) (h₀ : t₀ < 1)
    (hn : ∀ t ∈ Ioc t₀ 1, ray w t ∉ (f ∘ γ) '' transverse) : ∀ t ∈ Ioc t₀ 1, ray w t ∈ Out f γ a b := by
  intro t ht
  by_contra hc
  have hcl : ∀ s ∈ Ioc t₀ 1, ray w s ∈ Ocl f γ a b → ray w s ∈ Out f γ a b := by
    intro s hs k
    have hh := ray_half hw (h0.trans_lt hs.1)
    rcases P.ocl_cases k with h | h | h | ⟨y, hy, h⟩
    · exact h
    · exact absurd h (hn s hs)
    · exact absurd h (half_fin hh)
    · refine absurd (h ▸ hh) (P.near y hy (h ▸ half_fin hh) ?_).1
      rw [← h]; exact ray_norm hr ⟨h0.trans hs.1.le, hs.2⟩
  obtain ⟨s, hs, k1, k2⟩ := (isPreconnected_Ioc (a := t₀) (b := 1)) _ _ (P.out_open.preimage (ray_cont w)) (P.ocl_closed.isOpen_compl.preimage (ray_cont w))
    (fun s hs => by
      by_cases k : ray w s ∈ Ocl f γ a b
      · exact Or.inl (hcl s hs k)
      · exact Or.inr k) ⟨1, ⟨h₀, le_rfl⟩, h1⟩ ⟨t, ht, fun k => hc (hcl t ht k)⟩
  exact k2 (out_ocl k1)

theorem zero_arc (h0 : 0 < ρ) : pt 0 ∉ (f ∘ γ) '' transverse := by
  intro h
  obtain ⟨z, hz, e⟩ := P.arc_rect h (by show ‖(0 : ℂ)‖ < ρ; rwa [norm_zero])
  have := P.h₀ (P.sub₀ (P.gate_D ⟨z, hz, rfl⟩))
  rw [e] at this
  exact lt_irrefl _ (half_im this)

theorem ray_meets {w : ℂ} (hw : 0 < w.im) (hr : ‖w‖ < ρ) (h1 : ray w 1 ∈ Out f γ a b) : ∃ t ∈ Ioc (0 : ℝ) 1, ray w t ∈ (f ∘ γ) '' transverse := by
  by_contra hc
  push Not at hc
  have h := P.ray_out hw hr h1 le_rfl one_pos hc
  have h0 : ray w 0 ∈ Ocl f γ a b := by
    have : ray w 0 ∈ closure (ray w '' Ioc 0 1) := by
      refine (ray_cont w).continuousOn.image_closure (s := Ioc (0 : ℝ) 1) ⟨0, ?_, rfl⟩
      rw [closure_Ioc (by norm_num)]; exact ⟨le_rfl, zero_le_one⟩
    refine closure_minimal ?_ P.ocl_closed this
    rintro _ ⟨t, ht, rfl⟩; exact out_ocl (h t ht)
  have e : ray w 0 = pt 0 := congrArg pt (by rw [Complex.ofReal_zero, zero_mul])
  rw [e] at h0
  rcases P.ocl_cases h0 with k | k | k | ⟨y, hy, k⟩
  · exact lt_irrefl _ (half_im (P.dh (P.out_sub k)))
  · exact P.zero_arc ((norm_nonneg w).trans_lt hr) k
  · exact OnePoint.coe_ne_infty _ k
  · refine (P.near y hy (k ▸ OnePoint.coe_ne_infty _) ?_).2 k.symm
    rw [← k]; show ‖(0 : ℂ)‖ < ρ
    rw [norm_zero]; exact (norm_nonneg w).trans_lt hr

theorem rect_ok : IsPreconnected ((f ∘ γ) '' rect) ∧ (f ∘ γ) '' rect ⊆ half ∧ (∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ∉ (f ∘ γ) '' rect) ∧
    ∀ p ∈ (f ∘ γ) '' rect, ‖value p‖ ≤ R := by
  have hc : IsPreconnected rect := by
    have : rect = (Complex.reLm ⁻¹' Ioo (-4) 4) ∩ (Complex.imLm ⁻¹' Ioo 0 1) := by
      ext z
      show |z.re| < 4 ∧ z.im ∈ Ioo 0 1 ↔ z.re ∈ Ioo (-4) 4 ∧ z.im ∈ Ioo 0 1
      rw [abs_lt]; rfl
    rw [this]
    exact (((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)).isPreconnected
  refine ⟨hc.image _ (P.ring.fc.mono rect_sub), P.gate_D.trans P.dh, ?_, ?_⟩
  · rintro s u hu ⟨z, hz, e⟩; exact P.ring.off z hz s u hu e
  · rintro _ ⟨z, hz, rfl⟩; exact P.ring.radF z (rect_sub hz)

/-- **The place of the gate.** -/
theorem seat {p : Sph} (hp : p ∈ D₀) (hr : ‖value p‖ < ρ) : ∃ Y : Set Sph, IsPreconnected Y ∧ Y ⊆ half ∧ (∀ s, ∀ u ∈ Icc (0 : ℝ) 1, C s u ∉ Y) ∧
    (∀ q ∈ Y, ‖value q‖ ≤ R) ∧ p ∈ Y ∧ (f ∘ γ) ⟨-2, 1/2⟩ ∈ Y := by
  obtain ⟨r1, r2, r3, r4⟩ := P.rect_ok
  have hm : (f ∘ γ) ⟨-2, 1/2⟩ ∈ (f ∘ γ) '' rect := ⟨_, mid_lo.1, rfl⟩
  by_cases ha : p ∈ (f ∘ γ) '' transverse
  · exact ⟨_, r1, r2, r3, r4, P.arc_rect ha hr, hm⟩
  by_cases hi : p ∈ ins C r (f ∘ γ)
  · refine ⟨ins C r (f ∘ γ) ∪ (f ∘ γ) '' rect, IsPreconnected.union ((f ∘ γ) ⟨2, 1/2⟩) (P.hi_ins ⟨_, mid_hi, rfl⟩) ⟨_, mid_hi.1, rfl⟩ P.ring.ins_conn r1, union_subset P.ring.ins_half r2,
      fun s u hu k => k.elim (fun k => P.ring.off_all k s hu rfl) (r3 s u hu), fun q hq => hq.elim P.ring.ins_rad (r4 q), Or.inl hi, Or.inr hm⟩
  have ho : p ∈ Out f γ a b := by by_contra k; exact hi (P.mem_ins hp ha k)
  obtain ⟨w, hw, rfl⟩ := P.h₀ hp
  have hw : 0 < w.im := hw
  have hr : ‖w‖ < ρ := hr
  have e1 : ray w 1 = pt w := congrArg pt (by rw [Complex.ofReal_one, one_mul])
  have h1 : ray w 1 ∈ Out f γ a b := by rw [e1]; exact ho
  obtain ⟨t, ht, htm⟩ := P.ray_meets hw hr h1
  have hcp : IsCompact ((f ∘ γ) '' transverse) := by
    have : IsCompact transverse := by
      have e : transverse = (fun t : ℝ => (t : ℂ) * Complex.I) '' Icc 0 1 := by
        ext z; constructor
        · intro hz; exact ⟨z.im, hz.1.2, trans_eq hz⟩
        · rintro ⟨t, ht, rfl⟩; exact tI_mem ht
      rw [e]; exact isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)
    exact this.image_of_continuousOn (P.ring.fc.mono trans_sub)
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ ray w ⁻¹' ((f ∘ γ) '' transverse)) := isCompact_Icc.inter_right (hcp.isClosed.preimage (ray_cont w))
  obtain ⟨t₀, ⟨ht₀, hm₀⟩, hmax⟩ := hT.exists_isGreatest ⟨t, ⟨ht.1.le, ht.2⟩, htm⟩
  have hpos : 0 < t₀ := ht.1.trans_le (hmax ⟨⟨ht.1.le, ht.2⟩, htm⟩)
  have hlt : t₀ < 1 := lt_of_le_of_ne ht₀.2 fun e => ha (by have := (show ray w t₀ ∈ (f ∘ γ) '' transverse from hm₀); rwa [e, e1] at this)
  have hout := P.ray_out hw hr h1 ht₀.1 hlt fun s hs k => absurd (hmax ⟨⟨ht₀.1.trans hs.1.le, hs.2⟩, k⟩) (not_le.2 hs.1)
  have hr₀ := P.arc_rect hm₀ (ray_norm hr ht₀)
  have hD : ∀ s ∈ Icc t₀ 1, ray w s ∈ D₀ := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h
    · exact P.sub₀ (P.gate_D hr₀)
    · exact P.sub₀ (P.out_sub (hout s ⟨h, hs.2⟩))
  refine ⟨ray w '' Icc t₀ 1 ∪ (f ∘ γ) '' rect, IsPreconnected.union (ray w t₀) ⟨t₀, ⟨le_rfl, hlt.le⟩, rfl⟩ hr₀ (isPreconnected_Icc.image _ (ray_cont w).continuousOn) r1,
    union_subset ?_ r2, fun s u hu k => k.elim ?_ (r3 s u hu), fun q hq => hq.elim ?_ (r4 q), Or.inl ⟨1, ⟨hlt.le, le_rfl⟩, e1⟩, Or.inr hm⟩
  · rintro _ ⟨s, hs, rfl⟩; exact P.h₀ (hD s hs)
  · rintro ⟨v, hv, e⟩
    exact P.kS _ (hD v hv) (ray_norm hr ⟨ht₀.1.trans hv.1, hv.2⟩) s u hu e.symm
  · rintro ⟨v, hv, rfl⟩
    exact (ray_norm hr ⟨ht₀.1.trans hv.1, hv.2⟩).le.trans P.rho

end Pic

end IGBlueprint.Lib.N11_4Tfe
