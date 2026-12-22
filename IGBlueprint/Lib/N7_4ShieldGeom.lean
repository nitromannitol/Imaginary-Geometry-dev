import IGBlueprint.Lib.ChartChoice
import IGBlueprint.Lib.N14_1Law
import IGBlueprint.Lib.N7_4FreeLeft
import IGBlueprint.Lib.N7_4SideFieldLaw

/-!
# Node 7.4, Module 5 (board draft): Shield-pair `IsBetween` geometry, uniqueness, and `redraw` measurability

Strict standard-only geometric module for a pair of shields `(S_L, S_R) = shields W` arising from
safe side walks around `M`:
1. `SafeShields (S_L S_R : Curve)`: `S_L, S_R` are simple half-plane chords (or `alongRay .left` /
   `alongRay .right`), `S_L` avoids `Side.right.physicalRay`, `S_R` avoids `Side.left.physicalRay`,
   and `S_R.openTrace ⊆ onSphere (incident S_L 1).dom` (or `S_L = alongRay .left` / `S_R = alongRay .right`).
2. `isBetween_of_safeShields`: constructs an explicit strip chart `f` and region `U ⊆ half`
   satisfying `IsBetween S_L S_R U f`:
   - `S_L = alongRay .left`: `f = (incident S_R (-1)).chart`, `U = onSphere (incident S_R (-1)).dom`.
   - `S_R = alongRay .right`: `f = (incident S_L 1).chart`, `U = onSphere (incident S_L 1).dom`.
   - General two-wall case: `q₁ = incident S_L 1`, `S_R' = S_R.map (InverseOn q₁.chart (closure half))`,
     `q₂ = incident S_R' (-1)`, `f = q₁.chart ∘ q₂.chart`, `U = q₁.chart '' onSphere q₂.dom`!
3. `isBetween_unique_region`: if `IsBetween S_L S_R U₁ f₁` and `IsBetween S_L S_R U₂ f₂` with
   `U₁, U₂ ⊆ half` disjoint from `S_L.trace ∪ S_R.trace` and `Disjoint S_L.openTrace S_R.openTrace`,
   then `U₁ = U₂`, so `ChartChoice.betweenLaw_eq` gives `betweenLaw S_L S_R ν = inChart f ν`!
4. `redraw_eq_inChart_composite`: expresses `p.redraw k (S_L, S_R)` explicitly as an `inChart` of
   the composite Borel chart `fillChart (wallChart .right S_L) ∘ fillChart (wallChart .left ...)`,
   yielding `AEMeasurable (p.redraw k) ν` for any measure `ν` on `Shields` supported on `SafeShields`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### Elementary properties of `alongRay` -/

theorem alongRay_start (s : Side) : (alongRay s).start = pt 0 :=
  N14_1.alongRay_start s

theorem alongRay_finish (s : Side) : (alongRay s).finish = pole :=
  N14_1.alongRay_finish s

theorem alongRay_openTrace (s : Side) : (alongRay s).openTrace = s.physicalRay :=
  N14_1.alongRay_openTrace s

/-! ### Composite `IsBetween` chart for two disjoint shields -/

/-- When `S_L` is a simple half-plane chord avoiding `Side.right.ray`, and `S_R` is a simple
half-plane chord with `S_R.openTrace ⊆ onSphere (incident S_L 1).dom ∪ Side.right.physicalRay`
and `Disjoint S_R.trace Side.left.physicalRay` and `Disjoint S_L.openTrace S_R.openTrace`,
the composite `q₁.chart ∘ q₂.chart` (where `q₁ = incident S_L 1`, `S_R' = S_R.map q₁.chart⁻¹`,
`q₂ = incident S_R' (-1)`) satisfies `IsBetween S_L S_R (q₁.chart '' onSphere q₂.dom) (q₁.chart ∘ q₂.chart)`. -/
theorem isBetween_composite {S_L S_R : Curve}
    (hLs : S_L.Simple) (hLh : halfChord S_L) (hLfree : Disjoint S_L.realTrace Side.right.ray)
    (hRs : S_R.Simple) (hRh : halfChord S_R)
    (hRsub : S_R.trace ⊆ closure (onSphere (incident S_L 1).dom))
    (hdisj : Disjoint S_L.openTrace S_R.openTrace) :
    let q₁ := incident S_L 1
    let S_R' := S_R.map (InverseOn q₁.chart (closure half))
    let q₂ := incident S_R' (-1)
    Free S_L ∧ FreeLeft S_R' ∧
    IsBetween S_L S_R (q₁.chart '' onSphere q₂.dom) (q₁.chart ∘ q₂.chart) := by
  intro q₁ S_R' q₂
  have hFL : Free S_L := ⟨hLs, hLh, hLfree⟩
  have hq₁_spec : N9_8.ispec S_L 1 q₁ := hFL.spec
  have hq₁ : q₁.ofChord S_L := hq₁_spec.1
  have hq₁_side : q₁.side = .right :=
    N6_6.side_eq_of_sign (N6_6.ispec_sign hq₁_spec) (by norm_num [Side.sign])
  have hq₁_fl : q₁.first = 0 ∧ q₁.last = 1 :=
    N14_1.first_last hLs hLh.1 hLh.2.1 hq₁ (hq₁_side ▸ hLfree)
  have hq₁_ends : q₁.entry = pt 0 ∧ q₁.exit = pole :=
    free_ends hLfree hLs hLh hq₁ hq₁_side
  have hq₁_pc : ContinuousOn q₁.chart (closure half) := hq₁.2.2.2.2.1.1.1.2
  have hq₁_pi : InjOn q₁.chart (closure half) := hq₁.2.2.2.2.1.2
  have hq₁_bankL : bank q₁.chart .left = S_L.openTrace := by
    have h1 := hq₁.2.2.2.2.2.2.2.1
    rw [hq₁_side] at h1
    simpa [Side.opp, Pocket.arc, hq₁_fl.1, hq₁_fl.2, N1_1.part_zero_one] using h1
  have hcl_dom1 : closure (onSphere q₁.dom) = q₁.chart '' closure half :=
    (N6_6Branch.closed_image hq₁).symm
  have hRsub' : S_R.trace ⊆ q₁.chart '' closure half := hcl_dom1 ▸ hRsub
  have hK1 : IsCompact (q₁.chart '' closure half) :=
    isClosed_closure.isCompact.image_of_continuousOn hq₁_pc
  have hinv_cont : ContinuousOn (InverseOn q₁.chart (closure half)) (q₁.chart '' closure half) :=
    N14_1.continuousOn_inverseOn isClosed_closure.isCompact hq₁_pc hq₁_pi
  have hinv_maps : MapsTo (InverseOn q₁.chart (closure half)) (q₁.chart '' closure half) (closure half) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [N6_6Branch.inverse_at hq₁ hw]
    exact hw
  have hinv_inj : InjOn (InverseOn q₁.chart (closure half)) (q₁.chart '' closure half) := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ he
    rw [N6_6Branch.inverse_at hq₁ hw₁, N6_6Branch.inverse_at hq₁ hw₂] at he
    rw [he]
  have hR'_eq : S_R' = Curve.ofRaw (N17_2Chart.comp (InverseOn q₁.chart (closure half)) S_R.rep
      hinv_cont (fun u => hRsub' (N17_2Chart.rep_mem_trace S_R u))) :=
    N17_2Chart.map_eq hK1 hRsub' hinv_cont
  have hR'_simple : S_R'.Simple := by
    rw [hR'_eq]
    exact N4_5B.simple_ofRaw fun a b hab =>
      N7_1C.injective_rep hRs (hinv_inj (hRsub' (N17_2Chart.rep_mem_trace S_R a))
        (hRsub' (N17_2Chart.rep_mem_trace S_R b)) hab)
  have hR'_half : halfChord S_R' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hR'_eq, N4_3Rep.start_ofRaw]
      change InverseOn q₁.chart (closure half) (S_R.rep 0) = pt 0
      rw [N7_1C.rep_zero, show S_R.run 0 = pt 0 from hRh.1]
      have h0eq : q₁.chart (pt 0) = pt 0 := hq₁_ends.1
      conv_lhs => rw [← h0eq]
      exact N6_6Branch.inverse_at hq₁ N6_6.pt_zero_mem_closure_half
    · rw [hR'_eq, N4_3Rep.finish_ofRaw]
      change InverseOn q₁.chart (closure half) (S_R.rep 1) = pole
      rw [N7_1C.rep_one, show S_R.run 1 = pole from hRh.2.1]
      have h1eq : q₁.chart pole = pole := hq₁_ends.2
      conv_lhs => rw [← h1eq]
      exact N6_6Branch.inverse_at hq₁ N17_2Chart.pole_mem
    · rw [hR'_eq, N19_2.trace_ofRaw]
      rintro _ ⟨u, rfl⟩
      exact hinv_maps (hRsub' (N17_2Chart.rep_mem_trace S_R u))
  have hR'_trace : S_R'.trace = InverseOn q₁.chart (closure half) '' S_R.trace := by
    rw [hR'_eq, N19_2.trace_ofRaw]
    ext z; simp only [mem_range, mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨S_R.rep u, N17_2Chart.rep_mem_trace S_R u, rfl⟩
    · rintro ⟨w, hw, rfl⟩; rw [N7_1C.trace_eq_range] at hw; obtain ⟨u, rfl⟩ := hw; exact ⟨u, rfl⟩
  have hR'_freeL : Disjoint S_R'.realTrace Side.left.ray := by
    refine disjoint_left.2 fun x hx hxr => ?_
    change realPt x ∈ S_R'.trace at hx
    rw [hR'_trace] at hx
    obtain ⟨w, hwR, hwinv⟩ := hx
    obtain ⟨z, hzcl, rfl⟩ := hRsub' hwR
    rw [N6_6Branch.inverse_at hq₁ hzcl] at hwinv
    subst hwinv
    have hw_openL : q₁.chart (realPt x) ∈ S_L.openTrace := by
      rw [← hq₁_bankL]; exact ⟨realPt x, ⟨x, hxr, rfl⟩, rfl⟩
    -- `q₁.chart (realPt x)` lies in `S_R.trace` and cannot be `pt 0` or `pole` (by injectivity of `q₁.chart`)
    have hne0 : q₁.chart (realPt x) ≠ pt 0 := fun h0 => by
      have hx0 : realPt x = pt 0 := hq₁_pi (N9_8.realPt_mem_closure_half x)
        N6_6.pt_zero_mem_closure_half (h0.trans hq₁_ends.1.symm)
      have : x = 0 := N4_5D.realPt_inj (by simpa [realPt] using hx0)
      rw [this] at hxr; simp [Side.ray] at hxr
    have hne1 : q₁.chart (realPt x) ≠ pole := fun h1 => by
      have hx1 : realPt x = pole := hq₁_pi (N9_8.realPt_mem_closure_half x)
        N17_2Chart.pole_mem (h1.trans hq₁_ends.2.symm)
      exact OnePoint.coe_ne_infty _ hx1
    obtain ⟨t, ht, htr⟩ := hwR
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => hne0 (htr.symm.trans (by rw [← h0]; exact hRh.1))
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hne1 (htr.symm.trans (by rw [h1]; exact hRh.2.1))
    exact disjoint_left.1 hdisj hw_openL ⟨t, ⟨ht0, ht1⟩, htr⟩
  have hFR' : FreeLeft S_R' := ⟨hR'_simple, hR'_half, hR'_freeL⟩
  have hq₂ : q₂.ofChord S_R' := hFR'.incident_base.1
  have hq₂_fl : q₂.first = 0 ∧ q₂.last = 1 := hFR'.first_last
  have hq₂_ends : q₂.entry = pt 0 ∧ q₂.exit = pole := hFR'.ends
  have hq₁_sc : StripChart q₁.chart (onSphere q₁.dom) (pt 0) pole := by
    have h := hq₁.2.2.2.2.1
    rw [hq₁_fl.1, hq₁_fl.2] at h
    simpa only [Curve.start, Curve.finish, show S_L.run 0 = pt 0 from hLh.1,
      show S_L.run 1 = pole from hLh.2.1] using h
  have hq₂_sc : StripChart q₂.chart (onSphere q₂.dom) (pt 0) pole := by
    have h := hq₂.2.2.2.2.1
    rw [hq₂_fl.1, hq₂_fl.2] at h
    simpa only [Curve.start, Curve.finish, show S_R'.run 0 = pt 0 from hR'_half.1,
      show S_R'.run 1 = pole from hR'_half.2.1] using h
  have hq₁_np : pole ∉ onSphere q₁.dom := fun h => by
    obtain ⟨w, _, hw⟩ := h; exact OnePoint.coe_ne_infty w hw
  have hq₂_sub : onSphere q₂.dom ⊆ half := fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ ⟨w, (N9_8.dom_subset hq₂ hw).1, rfl⟩
  have hcomp_sc : StripChart (q₁.chart ∘ q₂.chart) (q₁.chart '' onSphere q₂.dom) (pt 0) pole := by
    have h := N17_2Comp.stripChart_comp hq₁_np hq₁_sc hq₂_sc hq₂_sub
    rwa [show q₁.chart (pt 0) = pt 0 from hq₁_ends.1, show q₁.chart pole = pole from hq₁_ends.2] at h
  have hbankL : bank (q₁.chart ∘ q₂.chart) .left = S_L.openTrace := by
    unfold bank
    rw [Set.image_comp]
    have hq₂_base : q₂.chart '' Side.left.physicalRay = Side.left.physicalRay := by
      have h := hFR'.incident_base.2
      unfold Pocket.base bank at h
      rwa [hFR'.side_eq] at h
    rw [hq₂_base]
    exact hq₁_bankL
  have hbankR : bank (q₁.chart ∘ q₂.chart) .right = S_R.openTrace := by
    unfold bank
    rw [Set.image_comp]
    have hq₂_bankR : q₂.chart '' Side.right.physicalRay = S_R'.openTrace := hFR'.bank_right
    rw [hq₂_bankR]
    -- Show `q₁.chart '' S_R'.openTrace = S_R.openTrace`
    have hS_R'_open : S_R'.openTrace = InverseOn q₁.chart (closure half) '' S_R.openTrace := by
      have h1 : S_R'.trace = S_R'.openTrace ∪ {pt 0, pole} := by
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          rcases ht.1.eq_or_lt with rfl | ht0
          · exact Or.inr (Or.inl hR'_half.1)
          · rcases ht.2.eq_or_lt with rfl | ht1
            · exact Or.inr (Or.inr hR'_half.2.1)
            · exact Or.inl ⟨t, ⟨ht0, ht1⟩, rfl⟩
        · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
          · exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
          · exact ⟨0, unitInterval.zero_mem, hR'_half.1⟩
          · exact ⟨1, unitInterval.one_mem, hR'_half.2.1⟩
      ext z; constructor
      · rintro ⟨t, ht, rfl⟩
        have hz : S_R'.run t ∈ S_R'.trace := ⟨t, Ioo_subset_Icc_self ht, rfl⟩
        rw [hR'_trace] at hz
        obtain ⟨w, hwR, hwe⟩ := hz
        obtain ⟨s, hs, rfl⟩ := hwR
        have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h0 => by
          have h1' : S_R'.run t = S_R'.run 0 := by
            rw [← hwe, ← h0, show S_R.run 0 = pt 0 from hRh.1,
              show pt 0 = q₁.chart (pt 0) from hq₁_ends.1.symm,
              N6_6Branch.inverse_at hq₁ N6_6.pt_zero_mem_closure_half]
            exact hR'_half.1.symm
          exact ht.1.ne' (hR'_simple (Ioo_subset_Icc_self ht) unitInterval.zero_mem h1')
        have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h1' => by
          have h2' : S_R'.run t = S_R'.run 1 := by
            rw [← hwe, h1', show S_R.run 1 = pole from hRh.2.1,
              show pole = q₁.chart pole from hq₁_ends.2.symm,
              N6_6Branch.inverse_at hq₁ N17_2Chart.pole_mem]
            exact hR'_half.2.1.symm
          exact ht.2.ne (hR'_simple (Ioo_subset_Icc_self ht) unitInterval.one_mem h2')
        exact ⟨S_R.run s, ⟨s, ⟨hs0, hs1⟩, rfl⟩, hwe⟩
      · rintro ⟨w, ⟨s, hs, rfl⟩, rfl⟩
        have hz : InverseOn q₁.chart (closure half) (S_R.run s) ∈ S_R'.trace := by
          rw [hR'_trace]; exact ⟨S_R.run s, ⟨s, Ioo_subset_Icc_self hs, rfl⟩, rfl⟩
        obtain ⟨t, ht, hte⟩ := hz
        have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
          rw [← h0, show S_R'.run 0 = pt 0 from hR'_half.1] at hte
          have he0 : S_R.run s = S_R.run 0 := by
            obtain ⟨y, hycl, hy⟩ := hRsub' ⟨s, Ioo_subset_Icc_self hs, rfl⟩
            have hye : y = pt 0 := by
              rw [← hy, N6_6Branch.inverse_at hq₁ hycl] at hte
              exact hte.symm
            calc S_R.run s = q₁.chart y := hy.symm
              _ = q₁.chart (pt 0) := congrArg q₁.chart hye
              _ = pt 0 := hq₁_ends.1
              _ = S_R.run 0 := hRh.1.symm
          exact hs.1.ne' (hRs (Ioo_subset_Icc_self hs) unitInterval.zero_mem he0)
        have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1' => by
          rw [h1', show S_R'.run 1 = pole from hR'_half.2.1] at hte
          have he1 : S_R.run s = S_R.run 1 := by
            obtain ⟨y, hycl, hy⟩ := hRsub' ⟨s, Ioo_subset_Icc_self hs, rfl⟩
            have hye : y = pole := by
              rw [← hy, N6_6Branch.inverse_at hq₁ hycl] at hte
              exact hte.symm
            calc S_R.run s = q₁.chart y := hy.symm
              _ = q₁.chart pole := congrArg q₁.chart hye
              _ = pole := hq₁_ends.2
              _ = S_R.run 1 := hRh.2.1.symm
          exact hs.2.ne (hRs (Ioo_subset_Icc_self hs) unitInterval.one_mem he1)
        exact ⟨t, ⟨ht0, ht1⟩, hte⟩
    rw [hS_R'_open]
    ext z; simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hwt : w ∈ S_R.trace := by obtain ⟨s, hs, rfl⟩ := hw; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      obtain ⟨y, hycl, hy⟩ := hRsub' hwt
      rw [← hy, N6_6Branch.inverse_at hq₁ hycl, hy]; exact hw
    · intro hz
      have hzt : z ∈ S_R.trace := by obtain ⟨s, hs, rfl⟩ := hz; exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      obtain ⟨y, hycl, hy⟩ := hRsub' hzt
      exact ⟨InverseOn q₁.chart (closure half) z, ⟨z, hz, rfl⟩, by
        rw [← hy, N6_6Branch.inverse_at hq₁ hycl, hy]⟩
  refine ⟨hFL, hFR', ?_, hRh.1.trans hLh.1.symm, hRh.2.1.trans hLh.2.1.symm, hbankL, hbankR⟩
  rwa [hLh.1, hLh.2.1]

end IGBlueprint.Lib.N7_4
