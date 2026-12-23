import IGBlueprint.Lib.N50_2FinYTrf
import IGBlueprint.Lib.N5_2P

/-!
# Node 50.2, step `LowStep`: the block of a disk under a similarity of the plane

`trav_sim`: if the charts of two lenses, and the two contours, agree up to a similarity of the plane, then the traversals of the disks agree up to the
dilation of the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib

/-- The similarity of the sphere. -/
def sms {a : ℂ} (ha : a ≠ 0) (β : ℂ) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight β)).onePointCongr

theorem sms_pt {a : ℂ} (ha : a ≠ 0) (β z : ℂ) : sms ha β (pt z) = pt (a * z + β) := rfl

theorem start_mp {f : SphereMap} {c : Curve} (hf : Continuous f) : (c.map f).start = f c.start := by
  have h1 : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  rw [N17_2Chart.map_eq h1 subset_rfl hf.continuousOn, N4_3Rep.start_ofRaw, N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 0).symm

theorem finish_mp {f : SphereMap} {c : Curve} (hf : Continuous f) : (c.map f).finish = f c.finish := by
  have h1 : IsCompact c.trace := (N9_8.isClosed_trace c).isCompact
  rw [N17_2Chart.map_eq h1 subset_rfl hf.continuousOn, N4_3Rep.finish_ofRaw, N17_2Chart.comp_apply]
  exact congrArg f (N17_2Chart.run_coe c 1).symm

variable {c₁ c₂ : Contour} {l₁ l₂ : Lens} {a β z₁ z₂ : ℂ} {κ τ s : ℝ} {V₁ V₂ : Set ℂ}

/-- **The block of the image.** -/
theorem block_sim (A₁ : c₁.atArea) (A₂ : c₂.atArea) (ha : a ≠ 0) (hκ : 0 < κ) (e : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ))
    (hw₁ : points (l₁.window z₁) = V₁) (hw₂ : points (l₂.window z₂) = V₂) (hV : V₁ = (fun z => a * z + β) '' V₂) (b₂ : Bornology.IsBounded V₂)
    (b₁ : Bornology.IsBounded V₁) (o₁ : IsOpen V₁) (o₂ : IsOpen V₂) (t₁ : ∀ t, c₁.η t ∈ V₁ → c₁.through z₁ ≤ t) (t₂ : ∀ t, c₂.η t ∈ V₂ → c₂.through z₂ ≤ t)
    (hne : (tms c₂.η V₂).Nonempty) : (l₂.block z₂ (c₂.side z₂ .right)).map (sms ha β) = l₁.block z₁ (c₁.side z₁ .right) := by
  have inj : Function.Injective fun z : ℂ => a * z + β := fun x y hxy => mul_left_cancel₀ ha (add_right_cancel hxy)
  let φ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ κ hκ).trans (OrderIso.addRight τ)
  have hφ : ∀ t, φ t = κ * t + τ := fun t => rfl
  have q₁ : tms c₁.η V₁ = {t | c₁.through z₁ ≤ t ∧ c₁.η t ∈ V₁} := ext fun t => ⟨fun h => ⟨t₁ t h, h⟩, fun h => h.2⟩
  have q₂ : tms c₂.η V₂ = {t | c₂.through z₂ ≤ t ∧ c₂.η t ∈ V₂} := ext fun t => ⟨fun h => ⟨t₂ t h, h⟩, fun h => h.2⟩
  have hQ : tms c₁.η V₁ = φ '' tms c₂.η V₂ := by
    ext t
    rw [hV]
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩
      have h1 : a * c₂.η (φ.symm t) + β = c₁.η t := by rw [e, ← hφ, φ.apply_symm_apply]
      have h2 : c₂.η (φ.symm t) = x := inj (h1.trans hxe.symm)
      show c₂.η _ ∈ V₂
      rw [h2]; exact hx
    · rintro ⟨r, hr, rfl⟩
      exact ⟨c₂.η r, hr, by rw [hφ]; exact e r⟩
  obtain ⟨bb, ba, -, -, p2⟩ := LastZ.block_piece A₂ (l := l₂) hw₂ b₂ o₂ q₂ hne
  obtain ⟨-, -, -, -, p1⟩ := LastZ.block_piece A₁ (l := l₁) hw₁ b₁ o₁ q₁ (by rw [hQ]; exact hne.image _)
  have i1 : sInf (tms c₁.η V₁) = φ (sInf (tms c₂.η V₂)) := by rw [hQ]; exact (φ.map_csInf' hne bb).symm
  have i2 : sSup (tms c₁.η V₁) = φ (sSup (tms c₂.η V₂)) := by rw [hQ]; exact (φ.map_csSup' hne ba).symm
  rw [p1, p2, i1, i2, hφ, hφ]
  show (Curve.ofFun fun u => pt (c₂.η _)).map _ = Curve.ofFun fun u => pt (c₁.η _)
  have hcu : Continuous fun u : ℝ => pt (c₂.η (sInf (tms c₂.η V₂) + (sSup (tms c₂.η V₂) - sInf (tms c₂.η V₂)) * u)) :=
    OnePoint.continuous_coe.comp (A₂.1.1.comp (by fun_prop))
  refine (N5_2.map_ofFun hcu.continuousOn (sms ha β).continuous).trans (congrArg Curve.ofFun (funext fun u => ?_))
  show pt (a * c₂.η _ + β) = _
  rw [e]
  congr 2; ring

/-- **The traversal of the image.** -/
theorem trav_sim (ha : a ≠ 0) (hs : 0 < s) {A₁ A₂ : Curve} (hb : (l₂.block z₂ A₂).map (sms ha β) = l₁.block z₁ A₁)
    (f₁ : ContinuousOn (l₁.chartAt z₁) (closure half)) (f₂ : ContinuousOn (l₂.chartAt z₂) (closure half)) (v₁ : l₁.valid) (v₂ : l₂.valid)
    (e : ∀ x ∈ H, a * (l₂.project x + z₂) + β = l₁.project (s * x) + z₁) (o₁ : l₁.orderedBlock z₁ A₁) (o₂ : l₂.orderedBlock z₂ A₂) :
    (l₂.traversalOf z₂ A₂).map (dilation s) = l₁.traversalOf z₁ A₁ := by
  obtain ⟨a1, a2, a3, a4⟩ : l₂.inCoordinates z₂ A₂ (l₂.traversalOf z₂ A₂) := Classical.epsilon_spec o₂.2.2.2.exists
  have hd := N36_2Fin.Scl.cont_dil hs
  have hm : MapsTo (dilation s) (closure half) (closure half) := N8_1Fin.dilation_mem hs
  have cK : IsCompact (closure half) := isClosed_closure.isCompact
  have hch : EqOn (sms ha β ∘ l₂.chartAt z₂) (l₁.chartAt z₁ ∘ dilation s) (closure half) := by
    refine EqOn.of_subset_closure ?_ ((sms ha β).continuous.comp_continuousOn f₂) (f₁.comp hd.continuousOn hm) subset_closure subset_rfl
    rintro _ ⟨x, hx, rfl⟩
    show sms ha β (l₂.chartAt z₂ (pt x)) = l₁.chartAt z₁ (dilation s (pt x))
    rw [PocketExist.dilation_pt, N34_5FinPrj.chartAt_pt v₂ _ hx, N34_5FinPrj.chartAt_pt v₁ _ (N36_2Fin.Scl.smul_H hs hx), sms_pt, e x hx]
  refine o₁.2.2.2.unique ⟨?_, ?_, N36_2Fin.Scl.trace_dil hs a3, ?_⟩ (Classical.epsilon_spec o₁.2.2.2.exists)
  · rw [start_mp hd, a1, PocketExist.dilation_pt, mul_zero]
  · rw [finish_mp hd, a2]; rfl
  · rw [N17_2Chart.map_map cK cK a3.subset hd.continuousOn hm f₁, ← N17_2Chart.map_congr a3.subset hch, ← hb, ← a4,
      N17_2Chart.map_map cK isCompact_univ a3.subset f₂ (mapsTo_univ _ _) (sms ha β).continuous.continuousOn]

/-! ### Two lenses of two marks -/

/-- A lens `l` at the mark `z` of the contour `c`, on the side `s`. -/
structure Len (c : Contour) (z : ℂ) (k : ℝ) (d : Walls) (s : Side) (l : Lens) : Prop where
  area : c.atArea
  once : ∀ t, c.η t = z ↔ t = c.through z
  disk : c.onDisks k d z s
  side : points (c.openSide z s) = LastZ.sd c (c.through z) s
  at_ : l.atWalls k d s

variable {k k' : ℝ} {d₁ d₂ : Walls} {e : Side}

theorem Len.cel (h : Len c₁ z₁ k d₁ e l₁) : Cel (owd c₁.η e) (points (l₁.window z₁)) fun x => l₁.project x + z₁ :=
  cel_lens h.area h.once h.disk h.side h.at_

/-- **The charts of two disks** which are similar in the plane. -/
theorem Len.chart (h₁ : Len c₁ z₁ k d₁ e l₁) (h₂ : Len c₂ z₂ k' d₂ e l₂) (ha : a ≠ 0) (hκ : 0 < κ) (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ))
    (hV : points (l₁.window z₁) = (fun z => a * z + β) '' points (l₂.window z₂)) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ H, a * (l₂.project x + z₂) + β = l₁.project (s * x) + z₁ := by
  have g := h₁.cel
  rw [hV] at g
  cases e
  · refine (h₂.cel.sim ha hκ (η := owd c₁.η .left) (τ := -τ) fun t => ?_).same g
    show a * c₂.η (-t) + β = c₁.η (-(κ * t + -τ))
    rw [hc]; congr 1; ring
  · exact (h₂.cel.sim ha hκ (η := owd c₁.η .right) hc).same g

/-- **The blocks of two lower disks** which are similar in the plane. -/
theorem Len.lower (h₁ : Len c₁ z₁ k d₁ .left l₁) (h₂ : Len c₂ z₂ k' d₂ .left l₂) (ha : a ≠ 0) (hκ : 0 < κ) (hc : ∀ t, a * c₂.η t + β = c₁.η (κ * t + τ))
    (hV : points (l₁.window z₁) = (fun z => a * z + β) '' points (l₂.window z₂)) (hs : 0 < s)
    (hx : ∀ x ∈ H, a * (l₂.project x + z₂) + β = l₁.project (s * x) + z₁) :
    (l₂.lowerBlock z₂ c₂).map (dilation s⁻¹) = l₁.lowerBlock z₁ c₁ := by
  obtain ⟨p1, p2, p3, p4⟩ := h₁.disk.2.2 l₁ h₁.at_
  obtain ⟨q1, q2, q3, q4⟩ := h₂.disk.2.2 l₂ h₂.at_
  have t : ∀ {c : Contour} {z : ℂ} {d : Walls} {l : Lens} {k : ℝ}, Len c z k d .left l → ∀ t, (N48_4Fin.bwc c z).η t ∈ points (l.window z) →
      (N48_4Fin.bwc c z).through z ≤ t := fun {c z d l k} h t ht => by
    have hsub : points (l.window z) ⊆ LastZ.sd c (c.through z) .left := h.side ▸ LastZ.comp_sub (h.disk.2.2 l h.at_).2.2.1
    rw [N48_4Fin.bwc_through h.once]
    by_contra hn
    exact hsub ht ⟨_, by show c.through z ≤ _; linarith [not_le.1 hn], rfl⟩
  have hne : (tms (N48_4Fin.bwc c₂ z₂).η (points (l₂.window z₂))).Nonempty := by
    obtain ⟨y, hy⟩ := LastZ.comp_ne q3
    obtain ⟨r, hr⟩ := h₂.area.2.1 y
    exact ⟨2 * c₂.through z₂ - r, by
      show c₂.η (2 * c₂.through z₂ - (2 * c₂.through z₂ - r)) ∈ points (l₂.window z₂)
      rw [sub_sub_cancel, hr]; exact hy⟩
  have hb := block_sim (β := β) (N48_4Fin.bwc_area (z := z₁) h₁.area) (N48_4Fin.bwc_area (z := z₂) h₂.area) ha hκ
    (τ := 2 * c₁.through z₁ - 2 * κ * c₂.through z₂ - τ) (fun t => by
      show a * c₂.η _ + β = c₁.η _
      rw [hc]; congr 1; ring) rfl rfl hV (win_bdd q1) (win_bdd p1) (l₁.window z₁).isOpen (l₂.window z₂).isOpen (t h₁) (t h₂) hne
  rw [← N48_4Fin.outward_bwc h₁.once, ← N48_4Fin.outward_bwc h₂.once] at hb
  have h5 := trav_sim ha hs hb p2.1.2 q2.1.2 h₁.at_.1.1 h₂.at_.1.1 hx p4 q4
  have hd := N36_2Fin.Scl.cont_dil hs
  have hd' := N36_2Fin.Scl.cont_dil (inv_pos.2 hs)
  have ex := N17_2Rev.continuous_exchange
  unfold Lens.lowerBlock
  rw [← h5, N3_2.rev_map isCompact_univ (subset_univ _) hd.continuousOn,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) ex.continuousOn (mapsTo_univ _ _) hd'.continuousOn,
    N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _) hd.continuousOn (mapsTo_univ _ _) ex.continuousOn]
  congr 1
  funext x
  exact (N17_2Rev.dilation_exchange (inv_pos.2 hs) x).trans (by rw [inv_inv]; rfl)

end IGBlueprint.Lib.N50_2Fin.LowY
