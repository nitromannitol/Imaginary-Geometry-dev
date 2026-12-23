import IGBlueprint.Lib.N11_4WlkRusFrt
import IGBlueprint.Lib.N11_4WlkRusOrd
import IGBlueprint.Lib.N11_4RusGate
import IGBlueprint.Lib.N11_4WlkChd
import IGBlueprint.Lib.N11_4WlkFrC

/-!
# Node 11.4, the departure of the redrawn chord, part R9: the far side of the gate

`side_keep`: the two charts see the first parts of the flanks from the same sides. `order_keep`: in the same order.
`far_joined`: the third clause of `UseStep`.

Copy of `N11_4RusFar` for a walk, written by `scratch/F114K/go2.py`: `Fit J` for `Fit J`, `Chd` for `x.OK J .redraw`, the level `6L`
for `5L`; the proofs are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Wlk.Rus

open IGBlueprint.Lib.N11_4Rus

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Fre IGBlueprint.Lib.N11_4Rdg

variable {J : Junction} {x : DepChord} {r : Side → ℝ} {N₀ : ℕ} {B₀ : ℝ} {P : Set Sph}
  {r₀ ε : ℝ} {K₁ U₀ S U : Set Sph} {b ℓ : Side → ℝ} {Q : Partition 1}

theorem use_regions (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x)
    (hPb : Disjoint P (J.box .free).F.box.area) (D : FreeDomain J r₀ K₁ U₀ S) (hS : S ⊆ J.e.near (-(6 * J.L)))
    (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U) (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) {N : ℕ} {B δ : ℝ}
    (hQ : Partition.validW Q N B δ) (hp : Placed J K₁ S ℓ Q) : Regions (x.zoomed J .redraw) Q := by
  refine regions_of_image hQ C.good (cut_closed D (x.key J)) (isClosed_depCut J .redraw x) (fun p hp => Or.inl (Or.inl hp))
    (halfCompl_subset_depCut J .redraw x) ?_ (comp_depCut ok) (alt_line D R C pole_mem_closure_half pole_not_half)
    (meet_region hJ ok hf hPb D hS R C hp) (keep_off hJ ok hf hk D hS R C hp) (fun q hq hK => ?_) (local_launch ok hf)
  · rw [show Q.d.region = U from C.region]
    exact R.comp
  · have h1 := alt_off hJ D R C (hp.fit hq)
    exact ⟨hk.low _ hK h1, R.punct _ (alt_cl C (seg_cl (hp.fit hq))) h1⟩

/-- The gate and the common part are seen in the chart of the chord. -/
theorem fit_seen (ok : Chd J x r N₀ B₀) {N : ℕ} {B δ : ℝ} (hQ : Partition.validW Q N B δ)
    (hR : Regions (x.zoomed J .redraw) Q) (hQg : Q.d.good) {q : Sph} (hq : q ∈ fitDom Q) :
    ∃ u ∈ closure half, (x.zoomed J .redraw).f u = Q.d.f q := by
  have hqc := fitDom_subset_closure hQ hq
  have : (𝓝[half] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqc
  have hc : Tendsto Q.d.f (𝓝[half] q) (𝓝 (Q.d.f q)) := (hQg.2.1.2 q hqc).mono subset_closure
  have h := mem_closure_of_tendsto hc (hR.near q hq)
  rw [N77_3Fin.closure_eq ok.good.2.1] at h
  exact h

/-- **The sides are kept.** -/
theorem side_keep (ok : Chd J x r N₀ B₀) (hk : KeyFits J K₁ x) (D : FreeDomain J r₀ K₁ U₀ S)
    (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U) (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) {N : ℕ} {B δ : ℝ}
    (hQ : Partition.validW Q N B δ) (hp : Placed J K₁ S ℓ Q) (hR : Regions (x.zoomed J .redraw) Q) {s : Side} {y : ℝ}
    (hy : y ∈ s.ray) (hq : realPt y ∈ fitDom Q) : ∃ v ∈ s.ray, (x.zoomed J .redraw).f (realPt v) = Q.d.f (realPt y) := by
  obtain ⟨h1, h2, h3, h4⟩ := C.shore s y hy (seg_real hy (hp.fit hq))
  obtain ⟨u, hu, e⟩ := fit_seen ok hQ hR C.good hq
  have hcut := hk.low _ (alt_line D R C (N2_9.realPt_mem_closure_half y) (real_not_half y)) h3
  have hun : u ∉ half := fun h => region_off ok (mem_image_of_mem _ h) (e ▸ hcut)
  rcases boundary_cases hu hun with rfl | rfl | ⟨s', v, hv, rfl⟩
  · exact absurd (e.symm.trans ok.launch) h4
  · refine absurd h2 ?_
    rw [← e, show (x.zoomed J .redraw).f pole = J.e.turn pole from ok.goal]
    exact goal_out J.e _
  · by_cases hs : s' = s
    · exact ⟨v, hs ▸ hv, e⟩
    · refine absurd (hk.apart _ _ (U_cl D R (alt_cl C (N2_9.realPt_mem_closure_half y))) h2 h1 ?_) h4
      rw [← side_opp, ← side_ne hs, ← e]
      exact bank_flk ok hv

theorem inw_mem {s : Side} {y : ℝ} (hy : y ∈ s.ray) : realPt y ∈ inw s |y| :=
  ⟨|y|, ⟨abs_nonneg _, le_rfl⟩, congrArg realPt (ray_abs hy).symm⟩

theorem inw_zero (s : Side) (y : ℝ) : pt 0 ∈ inw s |y| := ⟨0, ⟨le_rfl, abs_nonneg _⟩, by simp [realPt]⟩

theorem inw_cases {s : Side} {c : ℝ} {u : Sph} (h : u ∈ inw s c) : u = pt 0 ∨ ∃ y ∈ s.ray, |y| ≤ c ∧ u = realPt y := by
  obtain ⟨ρ, hρ, rfl⟩ := h
  rcases hρ.1.eq_or_lt with h | h
  · exact Or.inl (by rw [← h]; simp [realPt])
  · obtain ⟨h1, h2⟩ := ray_mk s h
    exact Or.inr ⟨_, h1, h2.trans_le hρ.2, rfl⟩

/-- **The order on a side is kept.** -/
theorem order_keep (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x)
    (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) (hp : Placed J K₁ S ℓ Q) {s : Side} {y y' v v' : ℝ}
    (hy : y ∈ s.ray) (hy' : y' ∈ s.ray) (hq : realPt y ∈ fitDom Q) (hq' : realPt y' ∈ fitDom Q) (hv : v ∈ s.ray)
    (hv' : v' ∈ s.ray) (e : (x.zoomed J .redraw).f (realPt v) = Q.d.f (realPt y))
    (e' : (x.zoomed J .redraw).f (realPt v') = Q.d.f (realPt y')) (h : |y| < |y'|) : |v| < |v'| := by
  have hl := seg_real hy (hp.fit hq)
  obtain ⟨h1, h2, -, -⟩ := C.shore s y hy hl
  obtain ⟨h1', h2', -, -⟩ := C.shore s y' hy' (seg_real hy' (hp.fit hq'))
  have hcl := fun y => N2_9.realPt_mem_closure_half y
  have hne : Q.d.f (realPt y) ≠ Q.d.f (realPt y') := fun k => by
    have := real_inj (C.inj _ (hp.fit hq') _ (hcl y) k)
    rw [this] at h
    exact lt_irrefl _ h
  have hvne : |v| ≠ |v'| := fun k => hne (by rw [← e, ← e', ray_same hv hv' k])
  refine lt_of_le_of_ne ?_ hvne
  rcases flank_order hJ ok hf _ h1 h1' h2 h2' hne with hb | hb
  · -- the chart of the chord on the side from the origin to `v'`
    have hE : IsPreconnected ((x.zoomed J .redraw).f '' inw s |v'|) :=
      (inw_conn s _).image _ (ok.good.2.1.2.mono (inw_cl s _))
    have hsub : (x.zoomed J .redraw).f '' inw s |v'| ⊆
        flk J x (departSide J.e s) ∪ shoreOf J (x.key J) (departSide J.e s) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases inw_cases hu with rfl | ⟨w, hw, -, rfl⟩
      · exact Or.inl ((show (x.zoomed J .redraw).f (pt 0) = J.e.turn (pt 0) from ok.launch) ▸ end_mem ok _)
      · exact Or.inl (bank_flk ok hw)
    obtain ⟨u, hu, e1⟩ := hb.pass hE hsub ⟨_, inw_zero s v', ok.launch⟩ ⟨_, inw_mem hv', e'⟩
    have hun := chord_unique ok hf (hcl v) (inw_cl s _ hu) (by rw [e]; exact win_sub hJ h2) (e1.trans e.symm)
    rcases inw_cases hu with h0 | ⟨w, -, hw', h0⟩
    · rw [h0] at hun
      have : v = 0 := by exact_mod_cast (OnePoint.coe_injective hun).symm
      rw [this, abs_zero]
      exact abs_nonneg _
    · rw [h0] at hun
      exact real_inj hun ▸ hw'
  · -- the alternative chart on the side from the origin to `y`
    exfalso
    have hE : IsPreconnected (Q.d.f '' inw s |y|) := (inw_conn s _).image _ (C.good.2.1.2.mono (inw_cl s _))
    have hsub : Q.d.f '' inw s |y| ⊆ flk J x (departSide J.e s) ∪ shoreOf J (x.key J) (departSide J.e s) := by
      rintro _ ⟨u, hu, rfl⟩
      rcases inw_cases hu with rfl | ⟨w, hw, hw', rfl⟩
      · exact Or.inl (alt_zero hJ C ▸ end_mem ok _)
      · exact Or.inr (C.shore s w hw (hw'.trans_lt hl)).1
    obtain ⟨u, hu, e1⟩ := hb.pass hE hsub ⟨_, inw_zero s y, alt_zero hJ C⟩ ⟨_, inw_mem hy, rfl⟩
    have hun := C.inj _ (hp.fit hq') _ (inw_cl s _ hu) e1
    rcases inw_cases hu with h0 | ⟨w, -, hw', h0⟩
    · rw [h0] at hun
      have : y' = 0 := by exact_mod_cast (OnePoint.coe_injective hun).symm
      rw [this, abs_zero] at h
      exact absurd h (not_lt.2 (abs_nonneg _))
    · rw [h0] at hun
      rw [real_inj hun] at hw'
      exact absurd h (not_lt.2 hw')

/-- **The third clause of `UseStep`.** -/
theorem far_joined (hJ : Fit J) (ok : Chd J x r N₀ B₀) (hf : FlankFacts J P x) (hk : KeyFits J K₁ x)
    (D : FreeDomain J r₀ K₁ U₀ S) (R : RedrawDomain J r₀ K₁ U₀ S (x.key J) U)
    (C : RedrawChart J r r₀ K₁ ε (x.key J) U Q.d b ℓ) {N : ℕ} {B δ : ℝ} (hQ : Partition.validW Q N B δ)
    (hp : Placed J K₁ S ℓ Q) (hR : Regions (x.zoomed J .redraw) Q) :
    ∃ T : Set Sph, IsPreconnected T ∧ T ⊆ closure half ∧ pole ∈ T ∧
      (∃ u ∈ T, (x.zoomed J .redraw).f u = Q.d.f (Q.gate 0 (1 + rCenter))) ∧
      Disjoint ((x.zoomed J .redraw).f '' T) (Q.d.f '' (Q.gate 0 '' transverse)) := by
  set φ := (x.zoomed J .redraw).f with hφ
  obtain ⟨s, y₁, hy₁, hyV, hline⟩ := far_rail hQ hp.cap
  obtain ⟨c1, c2, c3, c4⟩ := vert_conn hQ (Or.inl rfl)
  set V₁ : Set Sph := (fun v : ℝ => Q.gate 0 ⟨1, v⟩) '' Icc 0 1 with hV₁
  have hfc := fitDom_subset_closure hQ
  have hfcont : ContinuousOn Q.d.f V₁ := C.good.2.1.2.mono (c3.trans hfc)
  have hwin : ∀ q ∈ fitDom Q, Q.d.f q ∈ J.e.near (-(20 * J.L)) := fun q hq => alt_win hJ D R C (hp.fit hq)
  obtain ⟨v₁, hv₁, e₁⟩ := side_keep ok hk D R C hQ hp hR hy₁ (c3 hyV)
  -- the part over the cross line on the far side
  set M : Set Sph := closure half ∩ φ ⁻¹' (Q.d.f '' V₁) with hM
  have hMc : IsCompact M :=
    (ok.good.2.1.2.preimage_isClosed_of_isClosed isClosed_closure (c4.image_of_continuousOn hfcont).isClosed).isCompact
  have hMi : InjOn φ M := by
    rintro u hu v ⟨hv, q, hq, e⟩ h
    exact chord_unique ok hf hv hu.1 (by rw [show (x.zoomed J .redraw).f v = Q.d.f q from e.symm]; exact hwin q (c3 hq)) h
  have hcov : Q.d.f '' V₁ ⊆ φ '' M := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨u, hu, e⟩ := fit_seen ok hQ hR C.good (c3 hq)
    exact ⟨u, ⟨hu, q, hq, e.symm⟩, e⟩
  have hMp : IsPreconnected M := by
    have h := lift_conn hMc (ok.good.2.1.2.mono inter_subset_left) hMi (c1.image _ hfcont) hcov
    rwa [inter_eq_self_of_subset_left (fun u hu => hu.2)] at h
  have hvM : realPt v₁ ∈ M := ⟨N2_9.realPt_mem_closure_half _, _, hyV, e₁.symm⟩
  have hvO : realPt v₁ ∈ outw s |v₁| := Or.inl ⟨|v₁|, self_mem_Ici, congrArg realPt (ray_abs hv₁).symm⟩
  refine ⟨M ∪ outw s |v₁|, IsPreconnected.union _ hvM hvO hMp (outw_conn s _),
    union_subset inter_subset_left (outw_cl s _), Or.inr (Or.inr rfl), ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := hcov (mem_image_of_mem _ (⟨1 / 2, half_mem, rfl⟩ : Q.gate 0 ⟨1, 1 / 2⟩ ∈ V₁))
    exact ⟨u, Or.inl hu, by rw [far_eq]; exact e⟩
  rw [disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ ⟨z, hz, e⟩
  have hzf : z ∈ fitDom Q := by
    obtain ⟨w, hw, rfl⟩ := hz
    exact gate_mem_fitDom Q 0 (transverse_subset_withRails hw)
  rcases hu with ⟨-, q, hq, e'⟩ | ⟨ρ, hρ, rfl⟩ | rfl
  · have h1 := C.inj q (hp.fit (c3 hq)) z (hfc hzf) (e.trans e'.symm)
    exact disjoint_left.1 c2 hq (h1 ▸ hz)
  · have hv0 : 0 < |v₁| := abs_pos.2 fun h0 => by
      have h1 : 0 < s.sign * v₁ := hv₁
      rw [h0, mul_zero] at h1
      exact lt_irrefl _ h1
    obtain ⟨g1, g2⟩ := ray_mk s (hv0.trans_le hρ)
    set v := s.sign * ρ with hv
    by_cases hzh : z ∈ half
    · have h1 : Q.d.f z ∈ (x.zoomed J .redraw).region := by
        have h2 := hR.near z hzf
        rw [N17_2Far.isOpen_half.nhdsWithin_eq hzh] at h2
        exact h2.self_of_nhds
      exact region_off ok h1 (e ▸ flk_cut J x _ (bank_flk ok g1))
    · obtain ⟨s', y, hy, rfl, hlt⟩ := hline z hz hzh
      obtain ⟨v', hv', e2⟩ := side_keep ok hk D R C hQ hp hR hy hzf
      have h1 : v = v' := real_inj (chord_unique ok hf (N2_9.realPt_mem_closure_half v') (N2_9.realPt_mem_closure_half v)
        (by rw [e2]; exact hwin _ hzf) (e.symm.trans e2.symm))
      obtain rfl := ray_side hv' (h1 ▸ g1)
      have h2 := order_keep hJ ok hf C hp hy hy₁ hzf (c3 hyV) hv' hv₁ e2 e₁ (hlt rfl)
      rw [← h1, g2] at h2
      exact absurd h2 (not_lt.2 hρ)
  · refine goal_out J.e (20 * J.L) ?_
    have h1 : φ pole = J.e.turn pole := ok.goal
    rw [← h1, ← e]
    exact hwin z hzf

end Lib.N11_4Wlk.Rus
end IGBlueprint
