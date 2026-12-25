import MoT.Sk15JoinDef
import MoT.Sk16Join

/-!
# Test of the numbered statements 15.4 and 16.2: the items 1.2, 1.4, 1.5 follow from them
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- Item 1.2 from Theorem 15.4. -/
theorem item1_2_of (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ W₁).prod (wedge γ W₂)) :=
  (MoT.Sk15.join_15_4 γ W₁ W₂ hγ h₁ h₂).1

/-- Item 1.4 from Theorem 15.4. -/
theorem item1_4_of (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
      Matched γ (d .left) .right (d .right) .left) ∧
    Recovers (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) →
      ∀ i l h c, r i = some (l, h, c) → ∀ p G, Competitor d i p G →
        ∃ t : ℝ, 0 < t ∧ (∀ u ∈ unitInterval, p u = dilation t ((c 0).run u)) ∧
          ∀ s m, ((d s).out m).isSome → (d s).idx m = i → EqOn (G s m) (dilation t ∘ ((d s).piece m).F) half) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) →
      QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧
      qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' =
          restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  obtain ⟨-, a2, a3, a4, a5⟩ := MoT.Sk15.join_15_4 γ W₁ W₂ hγ h₁ h₂
  refine ⟨?_, a3, ?_, ?_⟩
  · filter_upwards [a2] with r hr d hd
    exact (hr.2 d hd).seam
  · filter_upwards [a4] with r hr d hd i l h c hi P G hP
    obtain ⟨ℓ, p₀, hℓ, h₀, -, hu⟩ := hr d hd
    have hi' : (r i).isSome := by rw [hi]; rfl
    obtain ⟨hm, hc⟩ := hℓ.1 i hi'
    obtain ⟨g, g1, g2, g3, -⟩ := clock_inv hm hc
    obtain ⟨e, -, he, hx⟩ := hu _ _ _ _ _ _ (competitor_realization hd hℓ h₀ hi' hP g1 g2 g3)
    obtain ⟨s, m, hsm, hsi⟩ := h₀.onto i hi'
    have hei : e i = i := by
      have := he s m hsm
      rwa [show (d s).idx m = i from hsi] at this
    obtain ⟨-, -, x, hx0, hx1, hx2⟩ := hx i hi'
    rw [hei] at hx1
    refine ⟨x, hx0, fun u hu' => ?_, fun s m hsm hidx => ?_⟩
    · have := hx1 l h c hi u hu'
      rwa [Function.update_self, Function.comp_apply, g3 u hu'] at this
    · have := hx2 s m hsm hidx
      simpa only [hidx, ite_true] using this
  · exact a5

/-- Item 1.5 from Theorem 16.2 and the statement on the field. -/
theorem item1_5_of (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) :
    HasLawOn (coneSlit γ W) (coneCut γ) (wedge γ W) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      Matched γ d .left d .right) ∧
    Recovers (coneSlit γ W) (coneCut γ) (DSphere.mk γ) ∧
    (∀ᵐ q ∂coneSlit γ W, ∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) →
      ∀ p G, ConeCompetitor d p G →
        ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p u = atInfinity (mulChart a) ((q.2 0).run u)) ∧
          ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half) ∧
    ∀ᵐ q ∂coneSlit γ W,
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane q.1))
        (planeArea γ q.1) ∧
      planeArea γ q.1 (q.2 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) q.1 ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((q.2 0).finiteTrace)ᶜ) h' =
          restrictField (win ((q.2 0).finiteTrace)ᶜ) q.1 → h' = q.1 := by
  obtain ⟨a1, a2, a3⟩ := MoT.Sk16.j16_2 γ W hγ hW
  refine ⟨a1, ?_, a2, ?_, MoT.Sk16.j16_field γ W hγ hW⟩
  · filter_upwards [a3] with q hq d hd
    obtain ⟨ℓ, p₀, hm, hc, h0, h1, hℓ, -⟩ := hq.2 d hd
    have hfin : ∀ s m x, (d.out m).isSome → 0 < x → bankPos γ d.out s m x < ⊤ := fun s m x hs hx => by
      have ht := piece_time hd hs s hx
      rw [← hℓ s m x hs hx, ← h1]
      exact hm ⟨ht.1.le, ht.2.le⟩ unitInterval.one_mem ht.2
    have hidx : ∀ m, (d.out m).isSome → d.idx m = 0 := fun m hs => by
      obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨l, h, c, hr, -⟩ := hd.1 m l' g hg
      by_contra hne
      simp [RawChain.single, hne] at hr
    refine ⟨hfin _, hfin _, fun m m' x y hs hs' hx hy => ?_⟩
    have ht := piece_time hd hs .left hx
    have ht' := piece_time hd hs' .right hy
    rw [← hℓ .left m x hs hx, ← hℓ .right m' y hs' hy, hidx m hs, hidx m' hs']
    exact ⟨fun h => congrArg ℓ h.2, fun h => ⟨rfl, hm.injOn ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ h⟩⟩
  · filter_upwards [a3] with q hq d hd P G hP
    obtain ⟨ℓ, p₀, hm, hc, h0, h1, hℓ, -, -, hu⟩ := hq.2 d hd
    obtain ⟨g, g1, g2, g3, -⟩ := clock_inv hm hc
    have huniv : Icc (ℓ 0) (ℓ 1) = univ := by rw [h0, h1]; ext y; simp
    have him : range (P ∘ g) = P '' unitInterval := by
      rw [← image_univ, ← huniv, image_comp, clock_image hm g2 g3]
    have hR : ConeRealization γ d.out (P ∘ g) G := by
      refine ⟨?_, ?_, ?_, ?_, hP.distinct, ?_⟩
      · rw [← continuousOn_univ, ← huniv]; exact hP.cont.comp g1 g2
      · rw [← h0, Function.comp_apply, g3 0 unitInterval.zero_mem]; exact hP.start
      · rw [← h1, Function.comp_apply, g3 1 unitInterval.one_mem]; exact hP.finish
      · rw [him]; exact hP.conf
      · obtain ⟨T, hT, hT', hl⟩ := hP.land
        refine ⟨ℓ '' T, ?_, fun s m x hs hx hy => ?_⟩
        · have h2 := clock_dense hc hT'
          rw [h0, h1] at h2
          have h3 : Dense (Ioo (0 : ℝ≥0∞) ⊤) := by
            have : closure (Ioo (0 : ℝ≥0∞) ⊤) = Icc 0 ⊤ := closure_Ioo ENNReal.zero_ne_top
            exact dense_iff_closure_eq.2 (by rw [this]; ext y; simp)
          exact dense_iff_closure_eq.2 (univ_subset_iff.1 (h3.closure_eq ▸ closure_minimal h2 isClosed_closure))
        · have ht := piece_time hd hs s hx
          have ht' : (d.piece m).u s x ∈ unitInterval := ⟨ht.1.le, ht.2.le⟩
          have hpos := hℓ s m x hs hx
          obtain ⟨u, hu1, hu2⟩ := hy
          have he : u = (d.piece m).u s x := hm.injOn ⟨(hT hu1).1.le, (hT hu1).2.le⟩ ht' (hu2.trans hpos.symm)
          rw [← hpos, Function.comp_apply, g3 _ ht']
          exact hl s m x hs hx (he ▸ hu1)
    obtain ⟨a, ha, hp, hG⟩ := hu _ _ hR
    refine ⟨a, ha, fun u hu' => ?_, hG⟩
    have := hp u hu'
    rwa [Function.comp_apply, g3 u hu'] at this

end MoT.Anc
