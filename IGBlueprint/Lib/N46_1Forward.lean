import IGBlueprint.Lib.N46_1Arms

/-! 46.1, from "sticks" to "follows": if each time a regular ray is on a point of its facing wall it runs forward on
that wall for a short time, then from any contact on it runs forward on the wall for ever, and to infinity. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N46_1

open IGBlueprint

/-- A path which sticks forward to a line, and has no finite limit off the pole, follows the line for ever. -/
theorem forward_of_sticky (u w : ℝ → ℂ) (hu : Continuous u)
    (hesc : ∀ z : ℂ, z ≠ 0 → ¬Tendsto (Complex.exp ∘ u) atTop (𝓝 z))
    (hwc : Continuous w) (hwi : Function.Injective w)
    (hbot : Tendsto (Complex.re ∘ w) atBot atBot) (htop : Tendsto (Complex.re ∘ w) atTop atTop)
    (T : ℝ) (hT : u T ∈ range w)
    (hstick : ∀ t ≥ T, ∀ s : ℝ, u t = w s → ∃ r > t, ∀ τ ∈ Icc t r, ∃ s' ≥ s, u τ = w s') :
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T, u t = w (σ t) := by
  have hnorm : ∀ {l : Filter ℝ}, Tendsto (Complex.re ∘ w) l atBot ∨ Tendsto (Complex.re ∘ w) l atTop →
      Tendsto (fun t => ‖w t‖) l atTop := by
    intro l h
    have habs : Tendsto (fun t => |(w t).re|) l atTop := by
      rcases h with h | h
      · exact tendsto_abs_atBot_atTop.comp h
      · exact tendsto_abs_atTop_atTop.comp h
    exact tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (w t)) habs
  have hprop : IsProperMap w := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hwc, ?_⟩
    rw [← Metric.cobounded_eq_cocompact (α := ℂ), ← tendsto_norm_atTop_iff_cobounded, cocompact_eq_atBot_atTop,
      tendsto_sup]
    exact ⟨hnorm (Or.inl hbot), hnorm (Or.inr htop)⟩
  have hemb : Topology.IsClosedEmbedding w :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hwc hwi hprop.isClosedMap
  have hclosed : IsClosed (u ⁻¹' range w) := hemb.isClosed_range.preimage hu
  have hon : ∀ t ≥ T, u t ∈ range w := by
    intro t ht
    have h : Icc T t ⊆ u ⁻¹' range w := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hclosed.inter isClosed_Icc) hT ?_
      rintro x ⟨⟨s, hs⟩, hx⟩
      obtain ⟨r, hr, h⟩ := hstick x hx.1 s hs.symm
      refine mem_of_superset (Icc_mem_nhdsGT hr) fun τ hτ => ?_
      obtain ⟨s', -, e⟩ := h τ hτ
      exact ⟨s', e.symm⟩
    exact h ⟨ht, le_rfl⟩
  set σ : ℝ → ℝ := fun t => Function.invFun w (u t) with hσ
  have hσe : ∀ t ≥ T, u t = w (σ t) := fun t ht => (Function.invFun_eq (hon t ht)).symm
  have hσc : ContinuousOn σ (Ici T) := by
    rw [hemb.isEmbedding.isInducing.continuousOn_iff]
    exact hu.continuousOn.congr fun t ht => (hσe t ht).symm
  have hmono : MonotoneOn σ (Ici T) := by
    intro a ha b _ hab
    have h : Icc a b ⊆ {t | σ a ≤ σ t} := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (le_refl (σ a)) ?_
      · have hc : ContinuousOn σ (Icc a b) := hσc.mono fun t ht => le_trans (mem_Ici.1 ha) ht.1
        have := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := σ a))
        rw [inter_comm] at this
        exact this
      · rintro x ⟨hax, hx⟩
        have hxT : T ≤ x := le_trans (mem_Ici.1 ha) hx.1
        obtain ⟨r, hr, h⟩ := hstick x hxT (σ x) (hσe x hxT)
        refine mem_of_superset (Icc_mem_nhdsGT hr) fun τ hτ => ?_
        obtain ⟨s', hs', e⟩ := h τ hτ
        have : σ τ = s' := by
          show Function.invFun w (u τ) = s'
          rw [e, Function.leftInverse_invFun hwi s']
        exact le_trans hax (this ▸ hs')
    exact h ⟨hab, le_rfl⟩
  refine ⟨σ, hmono, ?_, hσe⟩
  by_cases hunb : ∀ M : ℝ, ∃ t ≥ T, M < σ t
  · refine tendsto_atTop.2 fun M => ?_
    obtain ⟨t₀, ht₀, h⟩ := hunb M
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact le_trans h.le (hmono ht₀ (le_trans ht₀ ht) ht)
  · exfalso
    push Not at hunb
    obtain ⟨M, hM⟩ := hunb
    set f : ℝ → ℝ := fun t => σ (max t T) with hf
    have hfm : Monotone f := fun a b hab =>
      hmono (le_max_right a T) (le_max_right b T) (max_le_max hab le_rfl)
    have hfb : BddAbove (range f) := ⟨M, by rintro y ⟨t, rfl⟩; exact hM _ (le_max_right t T)⟩
    have hlim := tendsto_atTop_ciSup hfm hfb
    have h2 : Tendsto (Complex.exp ∘ u) atTop (𝓝 (Complex.exp (w (⨆ i, f i)))) := by
      refine (((Complex.continuous_exp.comp hwc).tendsto _).comp hlim).congr' ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      show Complex.exp (w (σ (max t T))) = Complex.exp (u t)
      rw [max_eq_left ht, ← hσe t ht]
    exact hesc _ (Complex.exp_ne_zero _) h2

/-- The regular ray `a` sticks forward to the line `w` at each positive time at which it is on it. -/
def Sticks (a : OffRay) (w : Passage) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ s : ℝ, a.u t = w.pos s → ∃ r > t, ∀ τ ∈ Icc t r, ∃ s' ≥ s, a.u τ = w.pos s'

theorem forward_of_sticks (a : OffRay) (w : Passage) (hw : w.line) (p : Seed) (u : ℂ) (v : ℝ)
    (h : Fld (⊤ : Window)) (ha : a.continuation p u v h) (hs : Sticks a w) (T : ℝ) (hT : 0 < T)
    (hc : a.u T ∈ w.pos '' w.I) :
    ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T, σ t ∈ w.I ∧ a.u t = w.pos (σ t) := by
  have hesc : ∀ z : ℂ, z ≠ 0 → ¬Tendsto (Complex.exp ∘ a.u) atTop (𝓝 z) := fun z hz =>
    ha.1.2.2.2.2 z ⟨by simp [points], hz⟩
  obtain ⟨s, -, e⟩ := hc
  obtain ⟨σ, h1, h2, h3⟩ := forward_of_sticky a.u w.pos ha.1.1 hesc hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2 T
    ⟨s, e⟩ (fun t ht s' e' => hs t (lt_of_lt_of_le hT ht) s' e')
  exact ⟨σ, h1, h2, fun t ht => ⟨by rw [hw.1]; exact mem_univ _, h3 t ht⟩⟩

/-- Both regular rays run forward on their facing walls from any contact on, as soon as they stick to them. -/
theorem wall_forward_of_sticks (p : Seed) (hp : p.good) (hq : p.q < 4) (u : ℂ)
    (h29 : type_of% @IGBlueprint.n29_12)
    (hline : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (wallLines p (sectorWalls p x.rep)).1.line ∧ (wallLines p (sectorWalls p x.rep)).2.line)
    (hsticks : ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      Sticks (regularArms p x.rep u).1 (wallLines p (sectorWalls p x.rep)).1 ∧
      Sticks (regularArms p x.rep u).2 (wallLines p (sectorWalls p x.rep)).2) :
    ∀ᵐ x ∂wpField p.r, stripInside p u x.rep →
      (∀ T : ℝ, 0 < T →
        (regularArms p x.rep u).1.u T ∈ (wallLines p (sectorWalls p x.rep)).1.pos ''
          (wallLines p (sectorWalls p x.rep)).1.I →
        ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T,
          σ t ∈ (wallLines p (sectorWalls p x.rep)).1.I ∧
            (regularArms p x.rep u).1.u t = (wallLines p (sectorWalls p x.rep)).1.pos (σ t)) ∧
      (∀ T : ℝ, 0 < T →
        (regularArms p x.rep u).2.u T ∈ (wallLines p (sectorWalls p x.rep)).2.pos ''
          (wallLines p (sectorWalls p x.rep)).2.I →
        ∃ σ : ℝ → ℝ, MonotoneOn σ (Ici T) ∧ Tendsto σ atTop atTop ∧ ∀ t ≥ T,
          σ t ∈ (wallLines p (sectorWalls p x.rep)).2.I ∧
            (regularArms p x.rep u).2.u t = (wallLines p (sectorWalls p x.rep)).2.pos (σ t)) := by
  filter_upwards [hline, hsticks, ae_arms_continuation p hp hq u h29] with x hl hs hc hin
  obtain ⟨l1, l2⟩ := hl hin
  obtain ⟨s1, s2⟩ := hs hin
  exact ⟨forward_of_sticks _ _ l1 p u _ _ hc.1 s1, forward_of_sticks _ _ l2 p u _ _ hc.2 s2⟩

end IGBlueprint.Lib.N46_1
