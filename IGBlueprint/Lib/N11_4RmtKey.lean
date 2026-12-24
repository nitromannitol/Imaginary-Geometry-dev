import IGBlueprint.Lib.N11_4RmtHed
import IGBlueprint.Lib.N11_4RdpKey
import IGBlueprint.Lib.N14_1FinTrcFwdLwd

/-!
# Node 11.4: the key at the top

`top_through`: two paths which run down from near the top and match there have, in the coordinates of the box, the same piece up to the level `ℓ`.
This is `N11_4Rdp.nearArc_match` at the top, for any two curves.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdp IGBlueprint.Lib.N11_3Fin

local notation "I" => unitInterval

theorem top_through {h r ℓ : ℝ} (hr : r < h + ℓ) {a a' : Curve} (hm : OrderedMatch (End.top.near r) a a')
    (s : high ℓ (dilation (Real.exp (-(End.top.sign * h))) (a.run 0))) (s' : high ℓ (dilation (Real.exp (-(End.top.sign * h))) (a'.run 0)))
    (f : low ℓ (dilation (Real.exp (-(End.top.sign * h))) (a.run 1))) (f' : low ℓ (dilation (Real.exp (-(End.top.sign * h))) (a'.run 1))) :
    (zoomEnd .top h a).through (atLevel ℓ) = (zoomEnd .top h a').through (atLevel ℓ) := by
  set δ : SphereMap := dilation (Real.exp (-(End.top.sign * h))) with hδ
  have δc : Continuous δ := N17_2Rev.continuous_dilation (Real.exp_pos _)
  -- before the circle the curve is high
  have up : ∀ a : Curve, high ℓ (δ (a.run 0)) → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ atLevel ℓ) → ¬ low ℓ (δ (a.run t)) := by
    intro a ha t ht hs hh
    have hP : IsPreconnected ((fun s => δ (a.run s)) '' Icc 0 t) :=
      isPreconnected_Icc.image _ ((δc.comp_continuousOn (N11_3Fin.run_cont a)).mono (Icc_subset_Icc_right ht.2))
    have hcov : (fun s => δ (a.run s)) '' Icc 0 t ⊆ {z | low ℓ z} ∪ {z | high ℓ z} := by
      rintro _ ⟨s, hs', rfl⟩
      rcases hs'.2.lt_or_eq with h1 | rfl
      · by_contra hn
        exact hs s ⟨hs'.1, hs'.2.trans ht.2⟩ h1 ⟨fun k => hn (Or.inr k), fun k => hn (Or.inl k)⟩
      · exact Or.inl hh
    obtain ⟨z, -, h1, h2⟩ := hP _ _ (isOpen_low ℓ) (isOpen_high ℓ) hcov
      ⟨_, mem_image_of_mem _ ⟨ht.1, le_rfl⟩, hh⟩ ⟨_, mem_image_of_mem _ ⟨le_rfl, ht.1⟩, ha⟩
    exact N10_8Fin.high_not_low h2 h1
  have inZ : ∀ a : Curve, high ℓ (δ (a.run 0)) → ∀ t ∈ I, (∀ s ∈ I, s < t → δ (a.run s) ∉ atLevel ℓ) → a.run t ∈ End.top.near r := by
    intro a ha t ht hs
    have h1 : high (r - h) (δ (a.run t)) := N14_1FinTrcFwd.high_of_not_low (by linarith) (up a ha t ht hs)
    have h3 := (zoom_mem_near .top h (r - h) _).1 (IGBlueprint.Lib.N11_4.near_top.2 h1)
    rwa [add_sub_cancel] at h3
  have hits : ∀ a : Curve, high ℓ (δ (a.run 0)) → low ℓ (δ (a.run 1)) → ∃ t ∈ I, δ (a.run t) ∈ atLevel ℓ := by
    intro a ha hb
    by_contra hn
    push Not at hn
    exact up a ha 1 I1 (fun s hs _ => hn s hs) hb
  exact through_match δc (circle_closed ℓ) hm (hits a s f) (hits a' s' f') (inZ a s) (inZ a' s')

end IGBlueprint.Lib.N11_4Rmt
