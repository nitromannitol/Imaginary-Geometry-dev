import IGBlueprint.Lib.PrintedP4OSRays
import IGBlueprint.Lib.PrintedP4OSPaths

/-!
# Arcs which do not cross: a flat contact, a shared stretch, the real line

Two arcs in the coordinate `w ↦ (w - z₀)⁻¹` do not cross if their shared stretches have finitely many ends and at the
remaining contacts one of them does not change sides of the other. The arcs of the real line cross nothing from the
closed half-plane.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedRays

open Set Filter Topology Metric
open IGBlueprint IGBlueprint.PrintedIV.OneSidedCore IGBlueprint.PrintedIV.OneSidedTouch
  IGBlueprint.PrintedIV.OneSidedPaths IGBlueprint.Lib.N30_1Fin IGBlueprint.Lib.N28_2Fin

/-- **Apart from a flat contact.** -/
theorem apart_of_flat {α β : ℝ → ℂ} (hα : Continuous α) (hβ : Continuous β) (hβi : InjOn β (Icc 0 1))
    (hov : (frontier (interior (α ⁻¹' (β '' Icc 0 1)))).Finite) {Bad : Set ℂ} (hBad : Bad.Finite)
    (hflat : ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ ρ ∈ Ioo (0 : ℝ) 1, α τ = β ρ → α τ ∉ Bad →
      τ ∉ closure (interior (α ⁻¹' (β '' Icc 0 1))) →
      ∃ F : ℂ ≃ₜ ℂ, Flat F β ρ ∧ NoSwitch (fun u => (F (α u)).im) τ) : Apart α β := by
  set W := α ⁻¹' (β '' Icc 0 1) with hW
  refine ⟨Bad ∪ {β 0, β 1} ∪ α '' frontier (interior W),
    (hBad.union (Set.toFinite _)).union (hov.image α), fun a b ha hab hb hZ => ?_⟩
  have hcl : IsClosed (β '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hβ).isClosed
  have hfr : ∀ s ∈ Ioo a b, s ∉ frontier (interior W) := fun s hs hf =>
    hZ s hs (Or.inr (mem_image_of_mem α hf))
  by_cases hin : (Ioo a b ∩ interior W).Nonempty
  · right
    have hsub : Ioo a b ⊆ interior W := by
      refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_interior
        (isClosed_closure (s := interior W)).isOpen_compl
        (Set.disjoint_left.2 fun s hs hs' => hs' (subset_closure hs)) (fun s hs => ?_) hin
      by_cases h1 : s ∈ closure (interior W)
      · left
        by_contra h2
        exact hfr s hs (by rw [isOpen_interior.frontier_eq]; exact ⟨h1, h2⟩)
      · exact Or.inr h1
    have h2 : Icc a b ⊆ W := by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (hsub.trans interior_subset) (hcl.preimage hα)
    exact image_subset_iff.2 h2
  · left
    refine nonCross_of_inner hab hα.continuousOn fun c d hac hcd hdb => ?_
    refine nonCross_of_sides hβ.continuousOn hβi (a0 := a) (b0 := b) hac hcd hdb hα.continuousOn
      (fun c' d' h1 h2 h3 => ?_) (fun t ht htv => ?_)
    · by_contra hcon
      push Not at hcon
      refine hin ?_
      obtain ⟨m, hm⟩ := nonempty_Ioo.2 h2
      refine ⟨m, ⟨h1.trans hm.1, hm.2.trans h3⟩, ?_⟩
      exact interior_maximal (s := W) (fun t ht => hcon t ht) isOpen_Ioo hm
    · have htab : t ∈ Ioo a b := ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt htab.1, htab.2.trans_le hb⟩
      have htc : t ∉ closure (interior W) := fun hc => by
        obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.1 hc (Ioo a b) isOpen_Ioo htab
        exact hin ⟨q, hq1, hq2⟩
      obtain ⟨ρ, hρ, he⟩ := htv
      have htZ := hZ t htab
      have hρ1 : ρ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne hρ.1 ?_, lt_of_le_of_ne hρ.2 ?_⟩
        · rintro rfl; exact htZ (Or.inl (Or.inr (Or.inl he.symm)))
        · rintro rfl; exact htZ (Or.inl (Or.inr (Or.inr he.symm)))
      obtain ⟨F, ⟨hF0, hFl⟩, hns⟩ := hflat t ht01 ρ hρ1 he.symm (fun hc => htZ (Or.inl (Or.inl hc))) htc
      obtain ⟨N, hNo, hN0, hN⟩ := IGBlueprint.Lib.N30_1RecordedFlattening.exists_real_bank_of_local_line hβ.continuousOn hβi hρ1 F
        hF0 hFl
      have hsymm : F.symm 0 = α t := by rw [← he, ← hF0, F.symm_apply_apply]
      refine ⟨F.symm, N, hsymm, hNo, by rw [hsymm, ← he]; exact hN0, fun z hz => hN z hz, ?_⟩
      exact ⟨hns.1, hns.2⟩

/-- **The shared stretches of two arcs have finitely many ends**, if the path of the first has finitely many ends of
shared stretches with the set `L` which near the second arc is that arc. -/
theorem overlap_finite_of_loc {w v x y : ℝ → ℂ} {g h : ℝ → ℝ} (A : ArcOf w x g) (B : ArcOf v y h) {L : Set ℂ}
    (hBL : v '' Ioo 0 1 ⊆ L) (hloc : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∀ᶠ z in 𝓝 (v ρ), z ∈ L → z ∈ v '' Icc 0 1)
    {I : Set ℝ} (hI : IsOpen I) (hgI : MapsTo g (Ioo 0 1) I)
    (hS : (frontier (interior (I ∩ x ⁻¹' L))).Finite) :
    (frontier (interior (w ⁻¹' (v '' Icc 0 1)))).Finite := by
  set W := w ⁻¹' (v '' Icc 0 1) with hW
  set S := I ∩ x ⁻¹' L with hSd
  have hvc : IsClosed (v '' Icc (0 : ℝ) 1) := (isCompact_Icc.image B.cont).isClosed
  set E : Set ℝ := Ioo 0 1 ∩ w ⁻¹' {v 0, v 1} with hE
  set G : Set ℝ := Ioo 0 1 ∩ g ⁻¹' frontier (interior S) with hG
  have hEf : E.Finite := by
    have h1 : ∀ z, (Ioo (0 : ℝ) 1 ∩ w ⁻¹' {z}).Subsingleton := fun z r hr s hs =>
      A.inj (Ioo_subset_Icc_self hr.1) (Ioo_subset_Icc_self hs.1) (hr.2.trans hs.2.symm)
    refine ((h1 (v 0)).finite.union (h1 (v 1)).finite).subset ?_
    rintro r ⟨hr, h2 | h2⟩
    exacts [Or.inl ⟨hr, h2⟩, Or.inr ⟨hr, h2⟩]
  have hGf : G.Finite := by
    refine Set.Finite.of_finite_image (hS.subset ?_) (A.mono.injOn.mono inter_subset_left)
    rintro _ ⟨r, hr, rfl⟩
    exact hr.2
  refine ((Set.toFinite {(0 : ℝ), 1}).union (hEf.union hGf)).subset fun p hp => ?_
  rcases lt_trichotomy p 0 with h0 | h0 | h0
  · exact (ArcOf.no_frontier isOpen_Iio A.low h0 hp).elim
  · exact Or.inl (Or.inl h0)
  rcases lt_trichotomy p 1 with h1 | h1 | h1
  swap
  · exact Or.inl (Or.inr h1)
  swap
  · exact (ArcOf.no_frontier isOpen_Ioi A.high h1 hp).elim
  have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  right
  by_cases hpE : w p ∈ ({v 0, v 1} : Set ℂ)
  · exact Or.inl ⟨hp01, hpE⟩
  refine Or.inr ⟨hp01, ?_⟩
  have hpW : p ∈ W := (hvc.preimage A.cont).closure_subset_iff.2 interior_subset (frontier_subset_closure hp)
  obtain ⟨ρ, hρ, he⟩ := hpW
  have hρ1 : ρ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hρ.1 ?_, lt_of_le_of_ne hρ.2 ?_⟩
    · rintro rfl; exact hpE (Or.inl he.symm)
    · rintro rfl; exact hpE (Or.inr he.symm)
  -- near `p` the two preimages agree
  have hev : ∀ᶠ r in 𝓝 p, r ∈ W ↔ g r ∈ S := by
    obtain ⟨F, hF⟩ : ∃ F : Set ℂ, F = v '' (Icc 0 1 \ Ioo 0 1) := ⟨_, rfl⟩
    have h3 : ∀ᶠ z in 𝓝 (v ρ), z ∈ v '' Icc 0 1 → z ∈ v '' Ioo 0 1 := by
      have h4 : v ρ ∉ v '' (Icc 0 1 \ Ioo 0 1) := by
        rintro ⟨s, hs, hse⟩
        exact hs.2 (B.inj hs.1 (Ioo_subset_Icc_self hρ1) hse ▸ hρ1)
      have h5 : IsClosed (v '' (Icc 0 1 \ Ioo 0 1)) :=
        ((isCompact_Icc.diff isOpen_Ioo).image B.cont).isClosed
      filter_upwards [h5.isOpen_compl.mem_nhds h4] with z hz
      rintro ⟨s, hs, rfl⟩
      exact ⟨s, by_contra fun h => hz ⟨s, ⟨hs, h⟩, rfl⟩, rfl⟩
    have hwv : Tendsto w (𝓝 p) (𝓝 (v ρ)) := he ▸ A.cont.continuousAt
    filter_upwards [hwv.eventually (hloc ρ hρ1), hwv.eventually h3, isOpen_Ioo.mem_nhds hp01] with r h4 h5 h6
    constructor
    · intro hr
      refine ⟨hgI h6, ?_⟩
      show x (g r) ∈ L
      rw [← A.read r h6]
      exact hBL (h5 hr)
    · intro hr
      refine h4 ?_
      rw [A.read r h6]
      exact hr.2
  -- the boundary is carried by the clock
  obtain ⟨O, hOs, hOo, hpO⟩ := _root_.eventually_nhds_iff.1 (hev.and (isOpen_Ioo.mem_nhds hp01))
  have hO1 : O ⊆ Ioo 0 1 := fun r hr => (hOs r hr).2
  have hgp : ContinuousAt g p := A.clock.continuousAt (isOpen_Ioo.mem_nhds hp01)
  have hgO : IsOpen (g '' O) := by
    have h1 : ∀ r ∈ O, g '' O ∈ 𝓝 (g r) := by
      intro r hr
      obtain ⟨c, d, hrcd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hOo.mem_nhds hr)
      obtain ⟨c', hc1, hc2⟩ := exists_between hrcd.1
      obtain ⟨d', hd1, hd2⟩ := exists_between hrcd.2
      have hsub : Icc c' d' ⊆ O := (Icc_subset_Ioo hc1 hd2).trans hcd
      have h3 := intermediate_value_Ioo (hc2.trans hd1).le (A.clock.mono (hsub.trans hO1))
      refine mem_of_superset (Ioo_mem_nhds ?_ ?_) (h3.trans (image_mono (Ioo_subset_Icc_self.trans hsub)))
      · exact A.mono (hO1 (hsub (left_mem_Icc.2 (hc2.trans hd1).le))) (hO1 hr) hc2
      · exact A.mono (hO1 hr) (hO1 (hsub (right_mem_Icc.2 (hc2.trans hd1).le))) hd1
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    exact h1 r hr
  rw [isOpen_interior.frontier_eq] at hp ⊢
  refine ⟨mem_closure_iff.2 fun U hU hgU => ?_, fun hi => hp.2 ?_⟩
  · have h2 : IsOpen (O ∩ g ⁻¹' U) := (A.clock.mono hO1).isOpen_inter_preimage hOo hU
    obtain ⟨q, hq, hqW⟩ := mem_closure_iff.1 hp.1 _ h2 ⟨hpO, hgU⟩
    have h3 : O ∩ g ⁻¹' U ∩ interior W ⊆ O ∩ g ⁻¹' (U ∩ S) := fun r hr =>
      ⟨hr.1.1, hr.1.2, (hOs r hr.1.1).1.1 (interior_subset (s := W) hr.2)⟩
    have h4 : IsOpen (g '' (O ∩ g ⁻¹' U ∩ interior W)) := by
      have h5 : g '' (O ∩ g ⁻¹' U ∩ interior W) = g '' O ∩ (g '' (O ∩ g ⁻¹' U ∩ interior W)) :=
        (inter_eq_right.2 (image_mono fun r hr => hr.1.1)).symm
      have h6 : ∀ r ∈ O ∩ g ⁻¹' U ∩ interior W, g '' (O ∩ g ⁻¹' U ∩ interior W) ∈ 𝓝 (g r) := by
        intro r hr
        have ho : IsOpen (O ∩ g ⁻¹' U ∩ interior W) := h2.inter isOpen_interior
        obtain ⟨c, d, hrcd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.1 (ho.mem_nhds hr)
        obtain ⟨c', hc1, hc2⟩ := exists_between hrcd.1
        obtain ⟨d', hd1, hd2⟩ := exists_between hrcd.2
        have hsub : Icc c' d' ⊆ O ∩ g ⁻¹' U ∩ interior W := (Icc_subset_Ioo hc1 hd2).trans hcd
        have hsub1 : Icc c' d' ⊆ Ioo 0 1 := fun s hs => hO1 (hsub hs).1.1
        have h7 := intermediate_value_Ioo (hc2.trans hd1).le (A.clock.mono hsub1)
        refine mem_of_superset (Ioo_mem_nhds ?_ ?_) (h7.trans (image_mono (Ioo_subset_Icc_self.trans hsub)))
        · exact A.mono (hsub1 (left_mem_Icc.2 (hc2.trans hd1).le)) (hO1 hr.1.1) hc2
        · exact A.mono (hO1 hr.1.1) (hsub1 (right_mem_Icc.2 (hc2.trans hd1).le)) hd1
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨r, hr, rfl⟩
      exact h6 r hr
    refine ⟨g q, hq.2, interior_maximal ?_ h4 (mem_image_of_mem g ⟨hq, hqW⟩)⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (h3 hr).2.2
  · have h2 : IsOpen (O ∩ g ⁻¹' interior S) := (A.clock.mono hO1).isOpen_inter_preimage hOo isOpen_interior
    exact interior_maximal (s := W) (fun r hr => (hOs r hr.1).1.2 (interior_subset (s := S) hr.2)) h2 ⟨hpO, hi⟩

/-- A flattening is carried to the coordinate `w ↦ (w - z₀)⁻¹`. -/
lemma flat_inv {z0 p : ℂ} {α β : ℝ → ℂ} {τ ρ : ℝ} (hα : ContinuousAt α τ) (hβ : ContinuousAt β ρ)
    (hτ : α τ = p) (hρ : β ρ = p) (hp : p ≠ z0) {F : ℂ ≃ₜ ℂ} (hF : Flat F β ρ)
    (hns : NoSwitch (fun u => (F (α u)).im) τ) :
    ∃ F' : ℂ ≃ₜ ℂ, Flat F' (fun u => (β u - z0)⁻¹) ρ ∧ NoSwitch (fun u => (F' ((α u - z0)⁻¹)).im) τ := by
  obtain ⟨H, hH⟩ := exists_homeo_near_inv hp
  have h1 : ∀ᶠ u in 𝓝 ρ, H (β u) = (β u - z0)⁻¹ := hβ.eventually (hρ ▸ hH)
  have h2 : ∀ᶠ u in 𝓝 τ, H (α u) = (α u - z0)⁻¹ := hα.eventually (hτ ▸ hH)
  have key : ∀ u w, H u = w → (H.symm.trans F) w = F u := fun u w h => by
    rw [← h]; simp
  refine ⟨H.symm.trans F, ⟨?_, ?_⟩, ?_⟩
  · rw [key _ _ h1.self_of_nhds]; exact hF.1
  · filter_upwards [hF.2, h1] with u h3 h4
    rw [key _ _ h4]; exact h3
  · refine noSwitch_congr (h2.mono fun u h => ?_) hns
    show (F (α u)).im = ((H.symm.trans F) ((α u - z0)⁻¹)).im
    rw [key _ _ h]

/-- The arc of the real line from `-R` to `R`, seen from `z₀`. -/
def realNear (R : ℝ) (z0 : ℂ) (r : ℝ) : ℂ := ((R * (2 * max 0 (min r 1) - 1) : ℝ) - z0 : ℂ)⁻¹

/-- The arc of the real line from `R` to `-R` through infinity, seen from `z₀`. -/
def realFar (R : ℝ) (z0 : ℂ) (r : ℝ) : ℂ :=
  ((1 - 2 * max 0 (min r 1) : ℝ) : ℂ) / ((R : ℂ) - ((1 - 2 * max 0 (min r 1) : ℝ) : ℂ) * z0)

private lemma clamp_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : max 0 (min r 1) = r := by
  rw [min_eq_left hr.2, max_eq_right hr.1]

private lemma den_ne {R q : ℝ} {z0 : ℂ} (hR : 0 < R) (hz : 0 < z0.im) : (R : ℂ) - (q : ℂ) * z0 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp [hz.ne'] at h1
  rw [h1] at h
  simp [hR.ne'] at h

private lemma sub_ne {x : ℝ} {z0 : ℂ} (hz : 0 < z0.im) : (x : ℂ) - z0 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  exact hz.ne' h1

lemma realNear_cont {R : ℝ} {z0 : ℂ} (hz : 0 < z0.im) : Continuous (realNear R z0) := by
  refine Continuous.inv₀ ?_ fun r => sub_ne hz
  fun_prop

lemma realFar_cont {R : ℝ} {z0 : ℂ} (hR : 0 < R) (hz : 0 < z0.im) : Continuous (realFar R z0) := by
  refine Continuous.div ?_ ?_ fun r => den_ne hR hz
  · fun_prop
  · fun_prop

lemma realNear_inj {R : ℝ} {z0 : ℂ} (hR : 0 < R) : InjOn (realNear R z0) (Icc 0 1) := by
  intro r hr s hs he
  rw [realNear, realNear, clamp_mem hr, clamp_mem hs] at he
  have h1 := sub_left_injective (inv_injective he)
  have h2 := Complex.ofReal_injective h1
  have h3 := mul_left_cancel₀ hR.ne' h2
  linarith

lemma realFar_inj {R : ℝ} {z0 : ℂ} (hR : 0 < R) (hz : 0 < z0.im) : InjOn (realFar R z0) (Icc 0 1) := by
  intro r hr s hs he
  rw [realFar, realFar, clamp_mem hr, clamp_mem hs, div_eq_div_iff (den_ne hR hz) (den_ne hR hz)] at he
  have h1 : ((1 - 2 * r : ℝ) : ℂ) * R = ((1 - 2 * s : ℝ) : ℂ) * R := by linear_combination he
  have h2 := Complex.ofReal_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hR.ne') h1)
  linarith

/-- The two arcs are the whole real line and the point at infinity. -/
lemma real_cover {R : ℝ} (z0 : ℂ) (hR : 0 < R) (x : ℝ) :
    ((x : ℂ) - z0)⁻¹ ∈ realNear R z0 '' Icc 0 1 ∨ ((x : ℂ) - z0)⁻¹ ∈ realFar R z0 '' Icc 0 1 := by
  rcases le_or_gt |x| R with h | h
  · left
    have h1 := abs_le.1 h
    have hr : (x / R + 1) / 2 ∈ Icc (0 : ℝ) 1 := by
      have a : -1 ≤ x / R := by rw [le_div_iff₀ hR]; linarith
      have b : x / R ≤ 1 := by rw [div_le_one hR]; exact h1.2
      constructor <;> linarith
    refine ⟨_, hr, ?_⟩
    rw [realNear, clamp_mem hr]
    have : R * (2 * ((x / R + 1) / 2) - 1) = x := by field_simp; ring
    rw [this]
  · right
    have hx : x ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; linarith
    have hr : (1 - R / x) / 2 ∈ Icc (0 : ℝ) 1 := by
      have a : |R / x| ≤ 1 := by
        rw [abs_div, abs_of_pos hR, div_le_one (hR.trans h)]; exact h.le
      have b := abs_le.1 a
      constructor <;> linarith
    refine ⟨_, hr, ?_⟩
    rw [realFar, clamp_mem hr]
    have h1 : (1 - 2 * ((1 - R / x) / 2)) = R / x := by ring
    rw [h1, Complex.ofReal_div]
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
    rw [show (R : ℂ) - (R : ℂ) / x * z0 = (R : ℂ) / x * (x - z0) by field_simp, div_mul_eq_div_div,
      div_self (div_ne_zero hRc hxc), one_div]

/-- A point of the two arcs is zero or comes from the real line. -/
lemma real_mem {R : ℝ} {z0 : ℂ} (hR : 0 < R) {w : ℂ}
    (h : w ∈ realNear R z0 '' Icc 0 1 ∨ w ∈ realFar R z0 '' Icc 0 1) :
    w = 0 ∨ ∃ x : ℝ, w = ((x : ℂ) - z0)⁻¹ := by
  rcases h with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · unfold realFar
    set q : ℝ := 1 - 2 * max 0 (min r 1) with hq
    rcases eq_or_ne q 0 with h0 | h0
    · left; rw [h0]; simp
    · right
      refine ⟨R / q, ?_⟩
      have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
      rw [Complex.ofReal_div, show (R : ℂ) / q - z0 = ((R : ℂ) - q * z0) / q by field_simp, inv_div]

/-- The inner points of the two arcs of the real line are different. -/
lemma realNear_not_far {R : ℝ} {z0 : ℂ} (hR : 0 < R) (hz : 0 < z0.im) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    realNear R z0 s ∉ realFar R z0 '' Icc 0 1 := by
  rintro ⟨r, hr, he⟩
  rw [realNear, realFar, clamp_mem hr, clamp_mem (Ioo_subset_Icc_self hs)] at he
  have ha : ((R * (2 * s - 1) : ℝ) : ℂ) - z0 ≠ 0 := sub_ne hz
  rw [inv_eq_one_div, div_eq_div_iff (den_ne hR hz) ha] at he
  have h1 : ((1 - 2 * r : ℝ) : ℂ) * ((R * (2 * s - 1) : ℝ) : ℂ) = (R : ℂ) := by linear_combination he
  have h2 : (1 - 2 * r) * (R * (2 * s - 1)) = R := by exact_mod_cast h1
  have h3 : (1 - 2 * r) * (2 * s - 1) = 1 := by
    refine mul_left_cancel₀ hR.ne' ?_
    linear_combination h2
  have h4 : |1 - 2 * r| ≤ 1 := abs_le.2 ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have h5 : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h6 := congrArg abs h3
  rw [abs_mul, abs_one] at h6
  nlinarith [abs_nonneg (1 - 2 * r), abs_nonneg (2 * s - 1)]

/-- **The real line crosses no path of the closed half-plane**: push the path up. -/
theorem nonCross_real {γ : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn γ (Icc a b)) {z0 : ℂ} (hz : 0 < z0.im)
    (hup : ∀ s ∈ Icc a b, 0 ≤ (γ s).im) (hne : ∀ s ∈ Icc a b, γ s ≠ z0) {B : Set ℂ}
    (hB : ∀ w ∈ B, w = 0 ∨ ∃ x : ℝ, w = ((x : ℂ) - z0)⁻¹) :
    NonCross B ((fun s => (γ s - z0)⁻¹) '' Icc a b) := by
  intro ε hε
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 1 with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  -- a height under which no point reaches `z₀`
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ s ∈ Icc a b, m ≤ ‖γ s - z0‖ := by
    rcases (Icc a b).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn h (hc.sub continuousOn_const).norm
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hne s0 hs0)), fun s hs => hmin hs⟩
  set G : ℝ × ℝ → ℂ := fun p => (γ p.1 + ((m / 2 * p.2 : ℝ) : ℂ) * Complex.I - z0)⁻¹ with hG
  have hGne : ∀ p ∈ K, γ p.1 + ((m / 2 * p.2 : ℝ) : ℂ) * Complex.I - z0 ≠ 0 := by
    intro p hp h0
    have h1 : ‖γ p.1 - z0‖ = m / 2 * p.2 := by
      have h2 : γ p.1 - z0 = -(((m / 2 * p.2 : ℝ) : ℂ) * Complex.I) := by linear_combination h0
      rw [h2, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by have := hp.2.1; positivity)]
    have h3 := hmle p.1 hp.1
    have h4 := hp.2.2
    nlinarith
  have hGc : ContinuousOn G K := by
    refine ContinuousOn.inv₀ (ContinuousOn.sub (ContinuousOn.add ?_ ?_) continuousOn_const) hGne
    · exact hc.comp continuousOn_fst fun p hp => hp.1
    · exact Continuous.continuousOn (by fun_prop)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1 (hKc.uniformContinuousOn_of_continuous hGc) ε hε
  set e : ℝ := min (δ / 2) 1 with he
  have he0 : 0 < e := lt_min (by linarith) one_pos
  have heK : ∀ s ∈ Icc a b, (s, e) ∈ K ∧ (s, (0 : ℝ)) ∈ K := fun s hs =>
    ⟨⟨hs, he0.le, min_le_right _ _⟩, ⟨hs, le_rfl, zero_le_one⟩⟩
  have hdist : ∀ s ∈ Icc a b, dist (G (s, e)) ((γ s - z0)⁻¹) < ε := by
    intro s hs
    have h1 : G (s, 0) = (γ s - z0)⁻¹ := by simp [hG]
    rw [← h1]
    refine huc _ (heK s hs).1 _ (heK s hs).2 ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos he0, max_eq_right he0.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  refine ⟨(fun s => G (s, e)) '' Icc a b, isPreconnected_Icc.image _ ?_, ?_, ?_, ?_⟩
  · exact hGc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => (heK s hs).1
  · rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hb
    have h0 := hGne _ (heK s hs).1
    have him : 0 < (γ s + ((m / 2 * e : ℝ) : ℂ) * Complex.I).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      have := hup s hs
      have : 0 < m / 2 * e := mul_pos (half_pos hm) he0
      linarith
    rcases hB _ hb with h | ⟨x, h⟩
    · exact h0 (inv_eq_zero.1 h)
    · have h1 := sub_left_injective (inv_injective h)
      simp only at h1
      rw [h1] at him
      simp at him
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hs, hdist s hs⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hs, by rw [dist_comm]; exact hdist s hs⟩

/-- **An arc of a path of the closed half-plane is apart from an arc of the real line.** -/
theorem apart_real {α γ β : ℝ → ℂ} (hα : Continuous α) (hγ : ContinuousOn γ (Ioo 0 1)) {z0 : ℂ} (hz : 0 < z0.im)
    (hup : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ (γ s).im) (hne : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ≠ z0)
    (he : ∀ s ∈ Ioo (0 : ℝ) 1, α s = (γ s - z0)⁻¹)
    (hB : ∀ w ∈ β '' Icc 0 1, w = 0 ∨ ∃ x : ℝ, w = ((x : ℂ) - z0)⁻¹) : Apart α β := by
  refine ⟨∅, finite_empty, fun a b ha hab hb _ => Or.inl ?_⟩
  refine nonCross_of_inner hab hα.continuousOn fun c d hac _ hdb => ?_
  have hsub : Icc c d ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo (ha.trans_lt hac) (hdb.trans_le hb)
  rw [image_congr fun s hs => he s (hsub hs)]
  exact nonCross_real (hγ.mono hsub) hz (fun s hs => hup s (hsub hs)) (fun s hs => hne s (hsub hs)) hB

end IGBlueprint.PrintedIV.OneSidedRays
